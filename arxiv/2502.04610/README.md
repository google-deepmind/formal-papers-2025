# `arxiv-2502.04610` — A Note on Logarithmic Mean Equicontinuity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Dominik Kwietniak, Jian Li, and Habibeh Pourmand, *A note on logarithmic mean equicontinuity*, *Journal of Dynamics and Differential Equations* (2025), DOI: `10.1007/s10884-025-10457-z` (`arXiv:2502.04610v2`, `Log-mean-equi20250825.tex`).

## Source & Attribution

- **Title**: *A note on logarithmic mean equicontinuity*
- **Author(s)**: Dominik Kwietniak, Jian Li, Habibeh Pourmand
- **Copyright**: Copyright © 2025 Dominik Kwietniak, Jian Li, Habibeh Pourmand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04610 (`arXiv:2502.04610v2`); DOI: https://doi.org/10.1007/s10884-025-10457-z; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, remark, lemma, proposition, theorem, and corollary in Sections 1–4 of `arXiv:2502.04610v2` — including the cited background results stated as numbered lemmas and theorems in the paper (Krylov–Bogolyubov empirical limit sets, Oxtoby's Cesàro and Weyl unique-ergodicity theorem, Gomilko–Kwietniak–Lemańczyk closed-convex-hull inclusion, Downarowicz–Glasner / Qiu–Zhao Weyl mean equicontinuity equivalence, Li–Tu–Ye minimal dichotomy, García-Ramos ergodic $\mu$-mean dichotomy, and Li's almost-everywhere lower-limit characterization of $\mu$-mean sensitivity) — is proved unconditionally under standard Lean axioms (`0` `sorry`, zero external megatheorems, and zero open-conjecture assumptions).

All declarations reside in `namespace Papers.arxiv_2502_04610` and build on Mathlib's `MetricSpace`, `CompactSpace`, `MeasureTheory.ProbabilityMeasure`, `TopologicalSpace.NonemptyCompacts` (Vietoris/Hausdorff hyperspace), `harmonic`, and `birkhoffAverage`, together with reusable ergodic-theoretic infrastructure in `PaperLib`.

## Module Mapping

| Module | Paper sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_04610.lean` | Sections 1–4 | Top-level umbrella re-exporting all six leaf modules. |
| `HarmonicAverages.lean` | Sections 1, 2, 3, 4 | Real harmonic numbers, harmonic sequence averages `harmonicAverage`, summation-by-parts identity, Toeplitz convergence, Lemma 2.6, harmonic Birkhoff averages `harmonicBirkhoffAverage`, shift telescoping bounds, and logarithmic orbit pseudometric `orbitLogMeanDist`. |
| `CesaroUniqueErgodicity.lean` | Section 2 (first half) | Invariant and ergodic probability measure sets `invariantProbMeasures` and `ergodicProbMeasures`, Lipschitz weak-$*$ metric `weakStarSeqDist` / `weakStarSeqMetricSpace`, Weyl filter `weylFilter` and averages `weylBirkhoffAverage`, empirical limit sets `empiricalLimitSet` ($V_T(x)$) and `weylEmpiricalLimitSet` ($\widetilde{V}_T(x)$), Lemma 2.1, Lemma 2.2, Proposition 2.3, and Theorem 2.4. |
| `LogEmpiricalLimitSets.lean` | Section 2 (middle) | Weyl harmonic averages `weylHarmonicBirkhoffAverage`, logarithmic empirical measures `logEmpiricalMeasure`, `logEmpiricalProbMeasure`, `weylLogEmpiricalProbMeasure`, limit sets `logEmpiricalLimitSet` ($V^{\log}_T(x)$) and `weylLogEmpiricalLimitSet` ($\widetilde{V}^{\log}_T(x)$), Lemma 2.7, Lemma 2.8, Remark 2.9, and Proposition 2.10. |
| `LogUniqueErgodicity.lean` | Section 2 (second half) | Ergodic harmonic Birkhoff characterizations Proposition 2.12, logarithmic genericity characterization Proposition 2.13, Proposition 2.14, and seven-way harmonic unique ergodicity Theorem 2.15. |
| `LogMeanEquicontinuity.lean` | Sections 1 & 3 | Topological equicontinuity and sensitivity predicates (`IsTopEquicontinuous`, `IsMeanEquicontinuous`, `IsLogMeanEquicontinuous`, `IsWeylMeanEquicontinuous`, `IsWeylLogMeanEquicontinuous`, `IsMeanSensitive`, `IsLogMeanSensitive`), Remarks 3.2 & 3.9, Lemma 3.3, Lemma 3.4, Theorem 3.5, Theorem 1.1, Theorem 3.7, Proposition 3.10, Theorem 3.12, Proposition 3.14, Corollary 3.15, and intended-domain witnesses on `AddCircle (1 : ℝ)` and `ℕ → Bool`. |
| `MeasureMeanEquicontinuity.lean` | Section 4 | Measure-relative predicates (`IsMeasureMeanEquicontinuous`, `IsMeasureMeanSensitive`, `IsMeasureLogMeanEquicontinuous`, `IsMeasureLogMeanSensitive`), Theorem 4.2, Theorem 4.3, Proposition 4.5, Theorem 4.6, and ergodic intended-domain witnesses on `AddCircle (1 : ℝ)` and `ℤ → Bool`. |

## Source Correspondence

| Source item (`Log-mean-equi20250825.tex`) | Lean declaration(s) (`Papers.arxiv_2502_04610.*`) | Module |
|:--- |:--- |:--- |
| Section 1, equicontinuity, mean equicontinuity, logarithmic mean equicontinuity (`lines 91–129`) | `IsTopEquicontinuous`, `IsMeanEquicontinuous`, `IsLogMeanEquicontinuous` | `LogMeanEquicontinuity.lean` |
| Theorem 1.1 (`lines 133–135`) | `isLogMeanEquicontinuous_iff_isMeanEquicontinuous`, `meanEquicontinuous_tfae` | `LogMeanEquicontinuity.lean` |
| Section 2, compatible weak-$*$ metric $\rho$ on $M(X)$ (`lines 159–166`) | `exists_dense_span_lipschitz_unitBall`, `weakStarSeqDist`, `weakStarSeqMetricSpace`, `tendsto_iff_tendsto_weakStarSeqDist_zero` | `CesaroUniqueErgodicity.lean` |
| Section 2, $M_T(X)$, $M_T^{\mathrm{erg}}(X)$, $V_T(x)$, $\widetilde{V}_T(x)$, generic & quasi-generic points, unique ergodicity (`lines 169–210`) | `invariantProbMeasures`, `ergodicProbMeasures`, `weylEmpiricalProbMeasure`, `empiricalLimitSet`, `weylEmpiricalLimitSet`, `IsGenericPoint` (upstream `Dynamics.IsGenericPoint`), `IsQuasiGenericPoint`, `isUniquelyErgodic_iff_exists_invariantProbMeasures_eq_singleton`, `isUniquelyErgodic_iff_exists_ergodicProbMeasures_eq_singleton` | `CesaroUniqueErgodicity.lean` |
| Lemma 2.1 (`lines 192–197`) | `empiricalLimitSet_nonempty`, `isClosed_empiricalLimitSet`, `empiricalLimitSet_subset_weylEmpiricalLimitSet`, `isClosed_weylEmpiricalLimitSet`, `weylEmpiricalLimitSet_subset_invariantProbMeasures`, `empiricalLimitSet_chain` | `CesaroUniqueErgodicity.lean` |
| Lemma 2.2 (`lines 202–205`) | `ae_isGenericPoint_of_mem_ergodicProbMeasures`, `ae_empiricalLimitSet_eq_singleton_of_ergodic`, `ae_empiricalLimitSet_eq_singleton_of_mem_ergodicProbMeasures` | `CesaroUniqueErgodicity.lean` |
| Proposition 2.3 (`lines 213–222`) | `isUniquelyErgodic_empiricalLimitSet_tfae` | `CesaroUniqueErgodicity.lean` |
| Theorem 2.4 (`lines 226–248`) | `isUniquelyErgodic_cesaro_weyl_tfae`, `tendstoUniformly_weylBirkhoffAverage_integral`, `eq_integral_uniqueErgodicMeasure_of_tendsto_birkhoffAverage`, `eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_birkhoffAverage`, `eq_integral_uniqueErgodicMeasure_of_tendsto_weylBirkhoffAverage`, `eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_weylBirkhoffAverage` | `CesaroUniqueErgodicity.lean` |
| Section 2, summation by parts & Lemma 2.6 (`lines 291–307`) | `harmonicAverage`, `harmonicAverage_eq_sum_by_parts`, `liminf_cesaro_le_liminf_harmonicAverage`, `liminf_harmonicAverage_le_limsup_harmonicAverage`, `limsup_harmonicAverage_le_limsup_cesaro`, `liminf_cesaro_le_harmonicAverage_le_limsup_cesaro` | `HarmonicAverages.lean` |
| Section 2, logarithmic empirical measures, $V^{\log}_T(x)$, $\widetilde{V}^{\log}_T(x)$, logarithmic generic points (`lines 309–326`) | `weylHarmonicBirkhoffAverage`, `logEmpiricalMeasure`, `logEmpiricalProbMeasure`, `weylLogEmpiricalProbMeasure`, `logEmpiricalLimitSet`, `weylLogEmpiricalLimitSet`, `IsLogGenericPoint`, `IsLogQuasiGenericPoint` | `LogEmpiricalLimitSets.lean` |
| Lemma 2.7 (`lines 329–335`) | `mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure`, `mem_invariantProbMeasures_of_tendsto_logEmpiricalProbMeasure_tendsto` | `LogEmpiricalLimitSets.lean` |
| Lemma 2.8 (`lines 361–366`) | `isClosed_logEmpiricalLimitSet`, `isClosed_weylLogEmpiricalLimitSet`, `logEmpiricalLimitSet_nonempty`, `logEmpiricalLimitSet_subset_weylLogEmpiricalLimitSet`, `weylLogEmpiricalLimitSet_subset_invariantProbMeasures`, `logEmpiricalLimitSet_chain` | `LogEmpiricalLimitSets.lean` |
| Remark 2.9 (`lines 377–380`) | `logEmpiricalLimitSet_apply_eq`, `logEmpiricalLimitSet_iterate_eq`, `weylLogEmpiricalLimitSet_apply_eq`, `weylLogEmpiricalLimitSet_iterate_eq` | `LogEmpiricalLimitSets.lean` |
| Proposition 2.10 (`lines 385–388`) | `logEmpiricalLimitSet_subset_closedConvexHull_empiricalLimitSet`, `logEmpiricalLimitSet_eq_singleton_of_empiricalLimitSet_eq_singleton` | `LogEmpiricalLimitSets.lean` |
| Proposition 2.12 (`lines 394–402`) | `ergodic_harmonicBirkhoffAverage_tfae`, `ergodic_iff_forall_tendsto_integral_abs_harmonicBirkhoffAverage`, `mem_ergodicProbMeasures_harmonicBirkhoffAverage_tfae` | `LogUniqueErgodicity.lean` |
| Proposition 2.13 (`lines 423–426`) | `ergodic_iff_ae_logEmpiricalLimitSet_eq_singleton` | `LogUniqueErgodicity.lean` |
| Proposition 2.14 (`lines 446–455`) | `isUniquelyErgodic_logEmpiricalLimitSet_tfae` | `LogUniqueErgodicity.lean` |
| Theorem 2.15 (`lines 471–493`) | `isUniquelyErgodic_harmonic_weyl_tfae`, `tendstoUniformly_harmonicBirkhoffAverage_integral`, `tendstoUniformly_weylHarmonicBirkhoffAverage_integral`, `eq_integral_uniqueErgodicMeasure_of_tendsto_harmonicBirkhoffAverage`, `eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_harmonicBirkhoffAverage`, `eq_integral_uniqueErgodicMeasure_of_tendsto_weylHarmonicBirkhoffAverage`, `eq_integral_uniqueErgodicMeasure_of_tendstoUniformly_weylHarmonicBirkhoffAverage` | `LogUniqueErgodicity.lean` |
| Definition 3.1 & Remark 3.2 (`lines 525–539`) | `IsMeanEquicontinuous`, `IsLogMeanEquicontinuous`, `IsMeanEquicontinuous.isLogMeanEquicontinuous` | `LogMeanEquicontinuity.lean` |
| Lemma 3.3 (`lines 544–548`) | `logEmpiricalLimitCompacts`, `continuous_logEmpiricalLimitCompacts_of_isLogMeanEquicontinuous` | `LogMeanEquicontinuity.lean` |
| Lemma 3.4 (`lines 583–586`) | `orbitClosure`, `orbitClosureMap`, `isUniquelyErgodic_orbitClosureMap_of_isLogMeanEquicontinuous` | `LogMeanEquicontinuity.lean` |
| Theorem 3.5 (`lines 598–601`) | `IsLogMeanEquicontinuous.isMeanEquicontinuous` | `LogMeanEquicontinuity.lean` |
| Definition 3.6 & Theorem 3.7 (`lines 619–634`) | `IsWeylMeanEquicontinuous`, `isWeylMeanEquicontinuous_iff_isMeanEquicontinuous` | `LogMeanEquicontinuity.lean` |
| Definition 3.8, Remark 3.9, & Proposition 3.10 (`lines 636–654`) | `IsWeylLogMeanEquicontinuous`, `IsWeylMeanEquicontinuous.isWeylLogMeanEquicontinuous`, `isLogMeanEquicontinuous_iff_isWeylLogMeanEquicontinuous` | `LogMeanEquicontinuity.lean` |
| Definition 3.11 & Theorem 3.12 (`lines 673–686`) | `IsMeanSensitive`, `isMeanEquicontinuous_or_isMeanSensitive_of_forall_dense_orbit`, `IsMinimalSubset.isMeanEquicontinuous_or_isMeanSensitive` | `LogMeanEquicontinuity.lean` |
| Definition 3.13, Proposition 3.14, & Corollary 3.15 (`lines 688–708`) | `IsLogMeanSensitive`, `isLogMeanEquicontinuous_or_isLogMeanSensitive_of_forall_dense_orbit`, `IsMinimalSubset.isLogMeanEquicontinuous_or_isLogMeanSensitive`, `isLogMeanSensitive_iff_isMeanSensitive_of_forall_dense_orbit`, `IsMinimalSubset.isLogMeanSensitive_iff_isMeanSensitive` | `LogMeanEquicontinuity.lean` |
| Definition 4.1 (`lines 721–733`) | `IsMeasureMeanEquicontinuous`, `IsMeasureMeanSensitive` | `MeasureMeanEquicontinuity.lean` |
| Theorem 4.2 (`lines 737–741`) | `isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic`, `isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_mem_ergodicProbMeasures` | `MeasureMeanEquicontinuity.lean` |
| Theorem 4.3 (`lines 744–751`) | `exists_pos_ae_liminf_cesaro_dist_ge_of_ergodic`, `exists_pos_ae_liminf_cesaro_dist_ge_of_isMeasureMeanSensitive`, `exists_pos_ae_liminf_cesaro_dist_ge_of_mem_ergodicProbMeasures` | `MeasureMeanEquicontinuity.lean` |
| Definition 4.4 (`lines 754–764`) | `IsMeasureLogMeanEquicontinuous`, `IsMeasureLogMeanSensitive` | `MeasureMeanEquicontinuity.lean` |
| Proposition 4.5 (`lines 766–770`) | `isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic`, `isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_mem_ergodicProbMeasures` | `MeasureMeanEquicontinuity.lean` |
| Theorem 4.6 (`lines 801–805`) | `isMeasureMeanEquicontinuous_iff_isMeasureLogMeanEquicontinuous_of_ergodic`, `isMeasureMeanEquicontinuous_iff_logMean_of_mem_ergodicProbMeasures` | `MeasureMeanEquicontinuity.lean` |

## Formalization Notes

- **Explicit `[Nonempty X]` convention in Theorems 2.4 and 2.15**: The source paper follows the standard topological-dynamics convention that the ambient compact metric space $X$ is nonempty. In `isUniquelyErgodic_cesaro_weyl_tfae` (Theorem 2.4) and `isUniquelyErgodic_harmonic_weyl_tfae` (Theorem 2.15), `[Nonempty X]` is stated explicitly as a typeclass hypothesis because on an empty space `X` all pointwise/uniform convergence assertions hold vacuously while `MeasureTheory.IsUniquelyErgodic T` is false.
