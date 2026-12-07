# Real Linear Operators and Numerical Ranges (`arXiv:2508.04347v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Real linear operators and numerical ranges*
- **Author(s)**: Damian Kołaczek, Vladimir Müller
- **Copyright**: Copyright © 2025 Damian Kołaczek, Vladimir Müller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04347 (`arXiv:2508.04347v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, remarks,
and two-dimensional examples of Damian Kołaczek and Vladimir Müller, *Real linear operators and
numerical ranges* (`arXiv:2508.04347v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2508_04347`.

All results are stated directly on Mathlib's `NormedSpace ℂ X`, `InnerProductSpace ℂ H`,
`ContinuousLinearMap` (`→L[ℝ]`, `→L[ℂ]`, `→L⋆[ℂ]`), `StrongDual ℂ X`, and `EuclideanSpace ℂ (Fin 2)`.

## Formalization Notes

* **Theorem 6.9 (`antilinear_numericalRadius_eq_opNorm_tfae`, `main.tex:1242-1250`)**: The
  formalization includes the nonzero-space assumption `[Nontrivial H]`. On the zero space
  `H₀ = EuclideanSpace ℂ (Fin 0)` (proved in
  `antilinear_numericalRadius_eq_opNorm_tfae_counterexample_zero_space`), `A = 0` satisfies
  `w(0) = ‖0‖ = 0` and `‖0‖ = ‖A₁‖ = 0`, whereas `realApproxPointSpectrum 0 = ∅` does not contain
  `{z | ‖z‖ = 0} = {0}`.
* **Theorem 6.10 (`opNorm_mem_realPointSpectrum_iff_hilbertNumericalRange_eq_closedBall`,
  `main.tex:1271-1274`)**: The formalization explicitly includes `(hdim : 2 ≤ Module.rank ℂ H)`,
  matching the standing `dim H ≥ 2` dichotomy cited immediately before Theorem 6.10
  (`main.tex:1266`). On the one-dimensional Hilbert space `H = ℂ` (proved in
  `opNorm_mem_realPointSpectrum_iff_hilbertNumericalRange_eq_closedBall_counterexample_one_dim`),
  the conjugation operator `A(z) = conj z` has `A₁ = A` and `1 ∈ σ_p(A₁)`, while its numerical
  range is the unit circle `{z | ‖z‖ = 1}` rather than the closed unit disk `{z | ‖z‖ ≤ 1}`.

## Module Map

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | [`Basic.lean`](Papers/arxiv_2508_04347/Basic.lean) | Automatic `ℝ`-linearity (Theorem 2.1 `real_smul_of_continuous_add`, `continuousRealLinearOfContinuousAdd`), canonical decomposition `Φ = T + A` (Theorem 2.2 `eq_complexLinearPart_add_complexAntilinearPart`, `existsUnique_linear_add_antilinear`), duals `linearDual` / `antilinearDual` / `realDual` (Propositions 2.3–2.4 `realDual_add`, `realDual_comp`), real-dual correspondence (Remark 2.5 `realFunctionalEquiv`, `realFunctionalEquiv_comp_realDual`), and range/kernel duality (Proposition 2.6 `isClosed_range_realDual_iff`, `injective_realDual_iff_denseRange`, `denseRange_weakDual_realDual_iff_injective`). |
| Sections 3–4 (Real Orthogonality & Spectrum) | [`OrthogonalityAndSpectrum.lean`](Papers/arxiv_2508_04347/OrthogonalityAndSpectrum.lean) | Norm monotonicity (Proposition 3.1 `norm_smul_linear_add_smul_antilinear_le`), Birkhoff–James orthogonality (Corollary 3.2 `isBirkhoffOrthogonal_linear_antilinear`, `isBirkhoffOrthogonal_antilinear_linear`), real spectra `realSpectrum`, `realPointSpectrum`, `realApproxPointSpectrum`, `realSurjectiveSpectrum`, empty-spectrum example (`realSpectrum_rotationExample_eq_empty`), Theorem 4.3 (`realSpectrum_subset_closedBall`, `realSpectrum_realDual`, `isCompact_realSpectrum`, `frontier_realSpectrum_subset`), and Theorem 4.4 (`exp_mul_mem_realPointSpectrum`, `exp_mul_mem_realApproxPointSpectrum`, `exp_mul_mem_realSurjectiveSpectrum`, `exp_mul_mem_realSpectrum`). |
| Section 5, Part 1 (Banach Numerical Range & BPB) | [`BishopPhelpsBollobas.lean`](Papers/arxiv_2508_04347/BishopPhelpsBollobas.lean) | Spatial pairs `spatialPairSet`, Banach numerical range `banachNumericalRange` (Definition 5.1), Bishop–Phelps–Bollobás theorem (Theorem 5.2 `bishop_phelps_bollobas`), Theorem 5.3 (`banachNumericalRange_subset_realDual`, `banachNumericalRange_realDual_subset_closure`, `banachNumericalRange_realDual_eq_of_surjective_doubleDual`), Theorem 5.4 (`realPointSpectrum_subset_banachNumericalRange`, `realApproxPointSpectrum_subset_closure_banachNumericalRange`, `realSpectrum_subset_closure_banachNumericalRange`), Lemma 5.5 (`sphere_subset_banachNumericalRange_add`), and topological winding-number obstruction (`not_zero_free_periodic_homotopy_neg_two_to_const`). |
| Section 5 (Renorming Support) | [`FiniteDimSmoothRenorming.lean`](Papers/arxiv_2508_04347/FiniteDimSmoothRenorming.lean) | Finite-dimensional complex smooth renorming, approximate duality maps (`exists_smooth_complex_dualityMap`), unit-sphere paths, and finite-dimensional invariant closures. |
| Section 5, Part 2a (Zero in Antilinear Range) | [`AntilinearZeroRange.lean`](Papers/arxiv_2508_04347/AntilinearZeroRange.lean) | Theorem 5.6 (`exists_spatialPair_antilinear_eq_zero`, `zero_mem_banachNumericalRange_antilinear`: `0 ∈ W(A)` when `rank_ℂ X ≥ 2`). |
| Section 5, Part 2b (Disk Union Structure) | [`BanachNumericalRange.lean`](Papers/arxiv_2508_04347/BanachNumericalRange.lean) | Proposition 5.7 (`closedBall_subset_banachNumericalRange_of_isSmoothNorm`, `closedBall_subset_banachNumericalRange_add_of_isSmoothNorm`), Theorem 5.8 (`closedBall_subset_banachNumericalRange_add`), Corollary 5.9 (`banachNumericalRange_add_eq_iUnion_closedBall`), Corollary 5.10 (`banachNumericalRange_add_smul_subset`, `banachNumericalRange_subset_banachNumericalRange_add`). |
| Section 6, Part 1 (Hilbert Numerical Range & Convexity) | [`HilbertConvexity.lean`](Papers/arxiv_2508_04347/HilbertConvexity.lean) | Hilbert real adjoint `hilbertAntilinearAdjoint` / `hilbertRealAdjoint`, spectral conjugation (`realSpectrum_hilbertRealAdjoint`), Hilbert numerical range `hilbertNumericalRange` & radius `hilbertNumericalRadius` (Definition 6.1), Theorem 6.2 (`closedBall_subset_hilbertNumericalRange_add`), Corollary 6.3, **Theorem 6.4 (`convex_hilbertNumericalRange`)**. |
| Section 6.2 (Numerical Radius & Duality) | [`HilbertRadiusAndExamples.lean`](Papers/arxiv_2508_04347/HilbertRadiusAndExamples.lean) | Remark 6.5 (`circletOperator`, `convex_hilbertNumericalRange_circletOperator_iff`), self-adjoint/skew-adjoint antilinear parts (`antilinearRealPart`, `antilinearImagPart`), Theorem 6.6 (`hilbertNumericalRadius_eq_opNorm_of_isSelfAdjoint`), Corollary 6.7 (`hilbertNumericalRange_antilinear_eq_antilinearRealPart`, `hilbertNumericalRadius_antilinear_eq`), Theorem 6.8 (`realSpectralRadius_eq_hilbertNumericalRadius_of_eq_opNorm`), Theorem 6.9 (`antilinear_numericalRadius_eq_opNorm_tfae`, `antilinear_numericalRadius_eq_opNorm_tfae_counterexample_zero_space`), Theorem 6.10 (`opNorm_mem_realPointSpectrum_iff_hilbertNumericalRange_eq_closedBall`, `opNorm_mem_realPointSpectrum_iff_hilbertNumericalRange_eq_closedBall_counterexample_one_dim`), Theorem 6.11 (`half_opNorm_add_two_smul_le_hilbertNumericalRadius`), Proposition 6.12 (`hilbertNumericalRange_hilbertRealAdjoint`). |
| Sections 6.3 & 7 (2D Numerical Range Examples) | [`Examples2D.lean`](Papers/arxiv_2508_04347/Examples2D.lean) | Examples 6.13, 6.14, 7.1, and 7.2 (`hilbertNumericalRange_example613Operator_eq_iUnion`, `hilbertNumericalRange_example613Operator_eq_convexHull`, `not_centrally_symmetric_hilbertNumericalRange_example613Operator`, `not_ellipticalDisc_hilbertNumericalRange_example613Operator`, `hilbertNumericalRange_example614Operator`, `convexHull_iUnion_sphere_subset_hilbertNumericalRange`, `hilbertNumericalRange_example72Operator_re_nonneg`, `isLeast_re_hilbertNumericalRange_example72Operator`, `im_inner_example72Operator_eq_Icc`, `imag_segment_subset_frontier_hilbertNumericalRange_example72Operator`). |
