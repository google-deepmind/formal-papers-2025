# On Gelation for the Smoluchowski Equation (`arXiv:2501.03867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On gelation for the Smoluchowski equation*
- **Author(s)**: Nicolas Fournier
- **Copyright**: Copyright © 2025 Nicolas Fournier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03867 (`arXiv:2501.03867`, version `v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, remarks, theorems, examples, and
propositions of Nicolas Fournier, *"On gelation for the Smoluchowski equation"*
(`arXiv:2501.03867v1`), in Lean 4 inside `namespace Papers.arxiv_2501_03867` under
standard Lean axioms.

The formalization models coagulation kernels $K : (0,\infty)^2 \to \mathbb{R}_+$ and
measure-valued weak solutions $(f_t)_{t \ge 0}$ on $(0,\infty)$ using Mathlib's
`MeasureTheory.Measure ℝ` and `ProbabilityTheory.Kernel ℝ ℝ`, together with the canonical
coagulation carrier `PaperLib.Analysis.Coagulation.Basic`. Every formalizable compiled
mathematical statement in `arXiv:2501.03867v1` (Section 2 and Section 3) is proved faithfully
following the paper's analytic and measure-theoretic arguments.

## Module Structure & Source Mapping

| Source Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Standing assumption & Definition 1 (Equations (2), (3), lines 140–163) | `Papers/arxiv-2501.03867/Basic.lean` | `IsMeasurableSymmKernel`, `testDiff`, `IsBoundedNonnegTestFun`, `IsWeakSolution`, `IsWeakSolution.integral_eq`, `IsWeakSolution.continuousOn_integral`, `IsWeakSolution.continuousOn_integral_of_moment_one_lt_top` |
| Remark 2 (lines 176–190) | `Papers/arxiv-2501.03867/Basic.lean` | `moment`, `IsWeakSolution.moment_one_le` |
| Gelation time & mass-conservation criterion (used throughout Theorem 3, Propositions 6, 7) | `Papers/arxiv-2501.03867/MassConservation.lean` | `gelationTime`, `IsGelling`, `IsWeakSolution.not_isGelling_iff`, `IsWeakSolution.moment_one_eq_of_lt_gelationTime`, `IsWeakSolution.moment_one_eq_of_lintegral_min_mul_lt_top`, `IsWeakSolution.not_isGelling_of_forall_lintegral_min_mul_lt_top` |
| Theorem 3 & condition (4) (lines 194–265) | `Papers/arxiv-2501.03867/Gelation.lean` | `slabLowerBound`, `invSqrtSlabIntegral`, `HasGelationSlabCondition`, `gelationTimeBound`, `IsWeakSolution.gelationTime_le`, `IsWeakSolution.isGelling_of_hasGelationSlabCondition`, `IsWeakSolution.gelationTime_le_of_minorant`, `IsWeakSolution.isGelling_of_minorant` |
| Remark 4 (lines 268–284) | `Papers/arxiv-2501.03867/HomogeneousExamples.lean` | `IsHomogeneousKernel`, `slabLowerBound_of_isHomogeneousKernel`, `hasGelationSlabCondition_of_continuous_homogeneous`, `IsWeakSolution.isGelling_of_continuous_homogeneous` |
| Example 5 (lines 287–298) | `Papers/arxiv-2501.03867/HomogeneousExamples.lean` | `exampleKernel1`–`exampleKernel4`, `hasGelationSlabCondition_exampleKernel1`–`hasGelationSlabCondition_exampleKernel4`, `IsWeakSolution.isGelling_of_ge_exampleKernel1`–`IsWeakSolution.isGelling_of_ge_exampleKernel4` |
| Proposition 6 (i) & (ii) (lines 326–508) | `Papers/arxiv-2501.03867/DyadicCriticalLog.lean` | `dyadicCriticalKernel`, `isGelling_dyadicCriticalKernel_of_two_lt`, `dyadicCritical_support_dyadic`, `dyadicCritical_dyadic_ode`, `dyadicCritical_dyadicMass_le`, `dyadicCritical_integral_mul_log_le`, `not_isGelling_dyadicCriticalKernel_of_mem_Ioc` |
| Proposition 7 (i) (lines 511–569) | `Papers/arxiv-2501.03867/CriticalLinearLog.lean` | `integral_mul_log_exp_one_add_le`, `moment_two_le_of_le_add_mul_log`, `not_isGelling_of_le_add_mul_log` |
| Proposition 7 (ii) (lines 516–519, 572–610) | `Papers/arxiv-2501.03867/CriticalLinearLogGelation.lean` | `criticalLogKappa`, `criticalLogMassBound`, `lintegral_sq_moment_one_le_of_add_mul_rpow_log_le`, `gelationTime_le_of_add_mul_rpow_log_le`, `isGelling_of_add_mul_rpow_log_le` |
