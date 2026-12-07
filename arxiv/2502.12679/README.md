# The Change of Variable Formula Integrals, do they have equal value?

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Oswaldo Rio Branco de Oliveira, *"The Change of Variable Formula Integrals, do they have equal value?"* (`arXiv:2502.12679v5`).

## Formalization Notes

### 1. Pointwise Differentiability Hypothesis in Saks's Theorem (Section 4, Lemma 6)

- **Source location**: `arXiv:2502.12679v5`, Section 4 (*Theorems used*), Lemma 6 (*Sak's Theorem on Critical Points*), lines 352–354 of `ChangeVariableTotal-ArXiv-V5.tex`.
- **Note**: Lemma 6 is stated for an arbitrary function $\varphi : I \to \mathbb{R}$ on an interval $I$ and a subset $T \subseteq I$ satisfying $\varphi' = 0$ almost everywhere on $T$, concluding that $\varphi(T)$ has Lebesgue measure zero, without assuming that $\varphi$ is differentiable at every point of $T$. Without pointwise differentiability on $T$, the conclusion does not hold: the Cantor–Lebesgue function $\varphi : [0, 1] \to [0, 1]$ is continuous and monotone, has derivative $\varphi'(x) = 0$ at every point outside the middle-thirds Cantor set (hence almost everywhere on $T = [0, 1]$), and satisfies $\varphi([0, 1]) = [0, 1]$, which has Lebesgue measure $1 \neq 0$. (In Saks [7, p. 227] and Serrin–Varberg [14], $\varphi$ is assumed differentiable at every point of $T$; in Corollary 2 of `arXiv:2502.12679v5`, $T = \{t \in (\alpha, \beta) : \varphi'(t) = 0\}$ lies inside $(\alpha, \beta)$ where $\varphi$ is assumed differentiable, so the application in Corollary 2 is unaffected.)
- **Formalized counterexample**: `Papers.arxiv_2502_12679.exists_continuousOn_Icc_ae_hasDerivAt_zero_volume_image_ne_zero` (together with `ae_hasDerivAt_zero_cantorFunction_Icc` and `volume_image_cantorFunction_Icc_eq_one`) in [`CriticalPoints.lean`](Papers/arxiv_2502_12679/CriticalPoints.lean), instantiated on the Cantor–Lebesgue function `TauCeti.cantorFunction` on $[0, 1]$.
- **Amended formal statements**: `Papers.arxiv_2502_12679.volume_image_eq_zero_of_differentiableAt_of_ae_deriv_eq_zero` and `Papers.arxiv_2502_12679.volume_image_eq_zero_of_differentiableWithinAt_of_ae_derivWithin_eq_zero` in [`CriticalPoints.lean`](Papers/arxiv_2502_12679/CriticalPoints.lean), which include pointwise differentiability of $\varphi$ on $T$ (respectively within an interval $I \supseteq T$) and prove $m(\varphi(T)) = 0$.

## Source & Attribution

- **Title**: *The Change of Variable Formula Integrals, do they have equal value?*
- **Author(s)**: Oswaldo Rio Branco de Oliveira
- **Copyright**: Copyright © 2025 Oswaldo Rio Branco de Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12679 (`arXiv:2502.12679v5`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | [`PrimitivesInterpolation.lean`](Papers/arxiv_2502_12679/PrimitivesInterpolation.lean) | `IsPrimitiveOn`, `HasPrimitiveOn`, `lowerDarbouxSum`, `partitionNorm`, `tendsto_lowerDarbouxSum_of_isRiemannIntegrableOn`, `ae_continuousAt_Ioo_of_isRiemannIntegrableOn`, `volume_eq_zero_iff_open_interval_cover`, `affineInterp`, `IsPiecewiseLinearContinuousOn` |
| Section 3 (Approximation) | [`Approximation.lean`](Papers/arxiv_2502_12679/Approximation.lean) | `approxPiecewiseLinear` and Approximation Lemma (Lemma 1): `approxPiecewiseLinear_nonneg`, `approxPiecewiseLinear_le`, `continuousOn_approxPiecewiseLinear`, `isPiecewiseLinearContinuousOn_approxPiecewiseLinear`, `tendsto_approxPiecewiseLinear_of_continuousWithinAt`, `lowerDarbouxSum_sub_integral_approxPiecewiseLinear_le`, `tendsto_integral_abs_approxPiecewiseLinear_sub` |
| Section 4 (Theorems used) | [`CriticalPoints.lean`](Papers/arxiv_2502_12679/CriticalPoints.lean) | `HasERealDerivAt`, Serrin–Varberg theorem (Lemma 2, `ae_deriv_eq_zero_of_erealDifferentiableAt_of_image_null`), elementary primitive change of variables (Lemma 3, `changeOfVariable_of_hasPrimitiveOn`), Lebesgue FTC (Lemma 4, `intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc`), quantitative openness (Lemma 5, `exists_offset_apply_eq_add_of_deriv_ne_zero`), Saks's theorem (Lemma 6, `volume_image_eq_zero_of_differentiableAt_of_ae_deriv_eq_zero`), and Cantor–Lebesgue counterexample (`exists_continuousOn_Icc_ae_hasDerivAt_zero_volume_image_ne_zero`) |
| Section 5 (First theorem) | [`ChangeOfVariablesFirst.lean`](Papers/arxiv_2502_12679/ChangeOfVariablesFirst.lean) | First Change of Variable Theorem (Theorem 1, `changeOfVariable_of_ae_continuousAt_deriv`) and endpoint-null indicator corollary (Corollary 1, `changeOfVariable_indicator_Icc_of_ae_continuousAt_deriv`) |
| Sections 6–7 (Second & third theorems) | [`ChangeOfVariablesSecond.lean`](Papers/arxiv_2502_12679/ChangeOfVariablesSecond.lean) | Second Change of Variable Theorem (Theorem 2, `changeOfVariable_of_ae_continuousWithinAt`), locally-integrable-derivative corollary (Corollary 2, `changeOfVariable_of_locally_integrable_deriv`), and Third Change of Variable Theorem (Theorem 3, `changeOfVariable_Icc`) |
| Section 8 (Improper integrals) | [`ImproperIntegrals.lean`](Papers/arxiv_2502_12679/ImproperIntegrals.lean) | `erealIoo`, `HasImproperRiemannIntegralOn`, `ImproperRiemannIntegrableOn`, `improperRiemannIntegral`, `hasImproperRiemannIntegralOn_of_isRiemannIntegrableOn`, and improper change-of-variable corollary (Corollary 3, `changeOfVariable_improperRiemannIntegral`) |
| Sections 9–10 (Examples & remarks) | [`ExamplesRemarks.lean`](Papers/arxiv_2502_12679/ExamplesRemarks.lean) | Examples 1 (`example1_integral`, `not_isRiemannIntegrableOn_example1_deriv`), 2 (`example2_integral`, `not_isRiemannIntegrableOn_example2_deriv`), 3 (`example3_improperRiemannIntegral`), and Remarks 1–6 (`cumMaxApprox_monotone_and_sandwiched`, `monotone_decomp_deriv_mul_comp`, `ae_continuousAt_deriv_of_ae_continuousAt_comp_ne_zero`, `exists_unbounded_outside_image_changeOfVariable`, `not_exists_pompeiu_substitution`) |
| Umbrella export | [`../arxiv_2502_12679.lean`](Papers/arxiv_2502_12679/) | Re-exports all modules above |
