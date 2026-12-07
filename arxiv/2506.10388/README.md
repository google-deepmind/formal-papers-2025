# Formalization of arXiv:2506.10388v2 — *A panoramic view of exponential attractors*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Radosław Czaja and Stefanie Sonner, *A panoramic view of exponential attractors* ([arXiv:2506.10388v2](https://arxiv.org/abs/2506.10388))
- **Source**: `Czaja-Sonner_revised.tex`
- **Root umbrella**: `Papers/arxiv_2506_10388.lean` (all declarations in `namespace Papers.arxiv_2506_10388`)
- **Upstream Foundations Reused**:
  - `TauCeti.Analysis.InnerProductSpace.JohnEllipsoid`, `TauCeti.Analysis.Normed.Module.BanachMazur`, `TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric`
  - `PaperLib.Dynamics.Semigroup.{BoxDimension, ExponentialAttractor, GlobalAttractor, OmegaLimit, PrecompactPseudometric}`, `PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure`, `PaperLib.Topology.MetricSpace.OpenCovering`

## Source & Attribution

- **Title**: *A panoramic view of exponential attractors*
- **Author(s)**: Radoslaw Czaja, Stefanie Sonner
- **Copyright**: Copyright © 2025–2026 Radoslaw Czaja, Stefanie Sonner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10388 (`arXiv:2506.10388v2`); arXiv math.DS (2025; revised 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **General-Time & Scalar-Field Generality (`SemigroupAttractorDefs.lean`, `DiscreteCriteria.lean`, `TimeStepSubdivision.lean`, `BanachMazurCovering.lean`)**:
   - Formulated semigroups (`IsTimeSemigroup`), global attractors (`IsGlobalAttractorSemigroup`), asymptotic closedness (`IsAsymptoticallyClosed`), asymptotic compactness (`IsAsymptoticallyCompactSemigroup`), iterated ball coverings (`HasIteratedBallCover`), and $T$-discrete exponential attractors (`IsDiscreteExponentialAttractor`) uniformly over general ordered additive time monoids `𝒯` covering both continuous time `ℝ≥0` and discrete time `ℕ`.
   - Proved all normed, Banach, and Hilbert covering, packing, and attractor dimension estimates uniformly over `{𝕜 : Type*} [RCLike 𝕜]` (`ℝ` or `ℂ`) with real dimension factor `rclikeRealDim 𝕜 n = Module.finrank ℝ 𝕜 * n` and general `n : ℕ` (including `0`).
2. **Complete Panorama Diagrams (Figures 1 & 2) (`QuasiStability.lean`, `Smoothing.lean`, `Squeezing.lean`, `Ladyzhenskaya.lean`)**:
   - Proved the Figure 1 equivalence between `HasIteratedBallCover` and existence of $T$-discrete exponential attractors (`exists_isDiscreteExponentialAttractor_iff_covering`), together with time-step subdivision $T \leftrightarrow T / N$ (`exists_isDiscreteExponentialAttractor_div_nat_iff`) and discrete-time equivalence (`exists_isDiscreteExponentialAttractor_nat_iff`).
   - Proved every arrow of the Figure 2 hierarchy connecting Ladyzhenskaya, squeezing, generalized squeezing, Type I/II smoothing, generalized smoothing, and quasi-stability, plus exact coincidence of the Type I smoothing and Ladyzhenskaya classes in inner product spaces (`exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaOn`) and sharpened Bieberbach–Urysohn / Pythagorean dimension bounds.
3. **$C^1$ Semigroups & Classical / Non-Autonomous Exponential Attractors (`C1Semigroup.lean`, `ClassicalAttractor.lean`)**:
   - Formalized Assumption $C^1$ on open neighborhoods of a global attractor (`SatisfiesAssumptionC1`), finite-dimensional unit-ball operator approximation (`unitBallApproxDefect`, `approxSubspaceDim`), F. John `√n` covering bounds, and iterated `k • T` derivative upgrades from `λ₀ ∈ (0, 1)` to `λ₀ ^ k₀ < 1 / 4`.
   - Captured the full quantifier strength of the Section 9 classical exponential attractor theorems (`exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover`, `exists_isExponentialAttractorSemigroup_uniform_of_isQuasiStableOn`) by constructing $\mathbf{M} = \mathbf{A} \cup \mathbf{E} = \mathrm{cl}_V \mathbf{E}$ prior to quantifying over $(T_2, \zeta, \nu)$, and constructed $T$-periodic non-autonomous exponential attractors (`IsNonAutonomousExponentialAttractor`, `exists_isNonAutonomousExponentialAttractor_of_hasIteratedBallCover`) via $\mathbf{M}(t) = \mathrm{cl}_V(S(t - \lfloor t / T \rfloor T)\mathbf{E_0})$ from spatial Lipschitz continuity alone.

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2506_10388`.

| Paper Item (`arXiv:2506.10388v2`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Figures 1–2 | `DiscreteCriteria.lean`, `Smoothing.lean`, `Squeezing.lean`, `Ladyzhenskaya.lean` | `exists_isDiscreteExponentialAttractor_iff_covering`, `HasGeneralizedSqueezingOn.hasGeneralizedSmoothingOn`, `IsLadyzhenskayaOn.isSqueezingOn`, `IsLadyzhenskayaOn.hasSmoothingTypeIOn`, `IsLadyzhenskayaOn.hasGeneralizedSqueezingOn`, `exists_hasSmoothingTypeIOn_iff_exists_isLadyzhenskayaOn` |
| Sec. 2, Defs. 2.1–2.2, Thm. 2.3, Rem. 2.4, Def. 2.5 | `OpenBallCovering.lean`, `SemigroupAttractorDefs.lean` | `Metric.internalOpenCoveringNumber`, `IsGlobalAttractorSemigroup`, `IsAsymptoticallyClosed`, `tfae_exists_isGlobalAttractorSemigroup`, `IsExponentialAttractorSemigroup`, `IsDiscreteExponentialAttractor` |
| Sec. 2, Thm. 2.6, Rems. 2.7–2.8, Cor. 2.9 | `DiscreteCriteria.lean` | `HasIteratedBallCover`, `exists_isPositivelyInvariant_of_hasIteratedBallCover`, `exists_countable_core_of_hasIteratedBallCover`, `exists_isDiscreteExponentialAttractor_iff_covering`, `exists_isDiscreteExponentialAttractor_of_isSeqClosedMapOn`, `exists_isDiscreteExponentialAttractor_of_isGlobalAttractorSemigroup` |
| Sec. 2, Thm. 2.10, Rem. 2.11 | `TimeStepSubdivision.lean`, `SemigroupAttractorDefs.lean` | `exists_isDiscreteExponentialAttractor_div_nat_of_hasIteratedBallCover`, `exists_isDiscreteExponentialAttractor_div_nat_iff`, `exists_isDiscreteExponentialAttractor_nat_iff`, `IsDiscreteExponentialAttractor.isDiscreteExponentialAttractor_nsmul` |
| Sec. 3, Rem. 3.1, Lem. 3.2, Def. 3.3, Thms. 3.4–3.5 | `QuasiStability.lean` | `distinguishableCard`, `diamRestrictedDistinguishableSup`, `diamCoveringNumber_image_le_mul_diamRestrictedDistinguishableSup`, `IsCompactSeminorm`, `IsQuasiStableOn`, `hasIteratedBallCover_of_isQuasiStableOn`, `exists_isDiscreteExponentialAttractor_of_isQuasiStableOn` |
| Sec. 4, Props. 4.1–4.2, Thm. 4.3 | `Smoothing.lean` | `IsCompactLinearEmbedding`, `HasGeneralizedSmoothingOn`, `HasGeneralizedSmoothingOn.isQuasiStableOn`, `isQuasiStableOn_of_norm_sub_le`, `exists_isDiscreteExponentialAttractor_of_hasGeneralizedSmoothingOn`, `exists_isDiscreteExponentialAttractor_of_compactEmbedding_norm_le` |
| Sec. 5, Def. 5.1, Prop. 5.2, Thm. 5.3, Rem. 5.4 | `Smoothing.lean` | `HasSmoothingTypeIOn`, `HasSmoothingTypeIIOn`, `hasIteratedBallCover_of_hasSmoothingTypeIOn`, `hasIteratedBallCover_of_hasSmoothingTypeIIOn`, `exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIOn`, `exists_isDiscreteExponentialAttractor_of_hasSmoothingTypeIIOn`, `embeddingCapacity`, `embeddingEntropy` |
| Sec. 6, Def. 6.1, Rem. 6.2, Props. 6.3–6.4, Thm. 6.5, Cor. 6.6, Rem. 6.7 | `BanachMazurCovering.lean`, `Squeezing.lean` | `rclikeRealDim`, `IsSqueezingOn`, `HasGeneralizedSqueezingOn`, `hasIteratedBallCover_four_mul_of_hasGeneralizedSqueezingOn`, `hasIteratedBallCover_of_hasGeneralizedSqueezingOn`, `exists_isDiscreteExponentialAttractor_of_hasGeneralizedSqueezingOn`, `exists_isDiscreteExponentialAttractor_of_isSqueezingWith_orthogonalProjection`, `isSqueezingWith_orthogonalProjectionOnto_sqrt_iff_or` |
| Sec. 7, Def. 7.1, Rem. 7.2, Props. 7.3–7.5, Thm. 7.6 | `Ladyzhenskaya.lean` | `IsLadyzhenskayaWith`, `IsLadyzhenskayaOn`, `IsLadyzhenskayaWith.isSqueezingWith`, `IsLadyzhenskayaWith.isSqueezingWith_orthogonalProjection`, `IsSqueezingWith.isLadyzhenskayaWith_orthogonalProjection`, `exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaOn`, `exists_isLadyzhenskayaOn_of_hasSmoothingTypeIOn`, `hasIteratedBallCover_of_isLadyzhenskayaWith_orthogonalProjection`, `exists_isDiscreteExponentialAttractor_of_isLadyzhenskayaWith_orthogonalProjection` |
| Sec. 8, Assump. $C^1$, Lems. 8.1–8.2, Thm. 8.3, Cor. 8.4, Rem. 8.5 | `BanachMazurCovering.lean`, `C1Semigroup.lean` | `unitBallApproxDefect`, `approxSubspaceDim`, `exists_finset_openBall_cover_closedBall_sqrt`, `SatisfiesAssumptionC1`, `exists_hasIteratedBallCover_of_satisfiesAssumptionC1`, `exists_isDiscreteExponentialAttractor_of_satisfiesAssumptionC1`, `exists_isDiscreteExponentialAttractor_nsmul_of_c1_lt_one` |
| Sec. 9, Thms. 9.1–9.2, Def. 9.3, Prop. 9.4 | `ClassicalAttractor.lean` | `exists_isExponentialAttractorSemigroup_uniform_of_hasIteratedBallCover`, `exists_isExponentialAttractorSemigroup_uniform_of_isQuasiStableOn`, `IsNonAutonomousExponentialAttractor`, `exists_isNonAutonomousExponentialAttractor_of_hasIteratedBallCover` |
| Sec. 10 | `SemigroupAttractorDefs.lean`, `QuasiStability.lean`, `ClassicalAttractor.lean` | `IsAsymptoticallyCompactSemigroup`, `IsQuasiStableOn.isAlphaContractionOn`, `IsQuasiStableOn.tendsto_kuratowskiMeasure_zero`, `IsQuasiStableOn.isAsymptoticallyCompactSemigroup`, `IsGlobalAttractorSemigroup.isExponentialAttractorSemigroup_of_isQuasiStableOn` |

## Module Breakdown

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2506_10388/OpenBallCovering.lean` | Internal open-ball covering numbers $N^V(G, \varepsilon)$ and geometric upper box-counting dimension criteria |
| `Papers/arxiv_2506_10388/BanachMazurCovering.lean` | `RCLike` real dimension, Hilbert `starProjection`, Banach–Mazur & Bieberbach–Urysohn packing, F. John `√n` ball covers, and operator approximation `ν_λ` |
| `Papers/arxiv_2506_10388/SemigroupAttractorDefs.lean` | General-time semigroups, global attractors, asymptotic closedness/compactness, and exponential attractor predicates |
| `Papers/arxiv_2506_10388/DiscreteCriteria.lean` | Iterated covering characterization of $T$-discrete exponential attractors, sequentially closed maps, and pre-existing global attractor criteria |
| `Papers/arxiv_2506_10388/TimeStepSubdivision.lean` | Quantitative $T / N$ time-step subdivision and discrete-time (`ℕ`) exponential attractor equivalences |
| `Papers/arxiv_2506_10388/QuasiStability.lean` | Precompact pseudometrics, Chueshov–Lasiecka covering lemma, quasi-stable semigroups, and Kuratowski $\alpha$-contractions |
| `Papers/arxiv_2506_10388/Smoothing.lean` | Compact linear embeddings, generalized smoothing, Type I/II smoothing, and Kolmogorov–Tikhomirov $\varepsilon$-capacity/entropy |
| `Papers/arxiv_2506_10388/Squeezing.lean` | Banach & Hilbert squeezing and generalized squeezing semigroups and Bieberbach–Urysohn dimension bounds |
| `Papers/arxiv_2506_10388/Ladyzhenskaya.lean` | Ladyzhenskaya-type semigroups, Figure 2 bridges, Hilbert smoothing equivalence, and Pythagorean covering bounds |
| `Papers/arxiv_2506_10388/C1Semigroup.lean` | Assumption $C^1$, compact-plus-contraction derivative coverings, and iterated `k • T` upgrades |
| `Papers/arxiv_2506_10388/ClassicalAttractor.lean` | Classical time-Hölder exponential attractors (uniform in $(T_2, \zeta, \nu)$), non-autonomous periodic attractors, and exponential global attractors |
| `Papers/arxiv_2506_10388.lean` | Root umbrella re-exporting all eleven modules |

## Formalization Notes

None.
