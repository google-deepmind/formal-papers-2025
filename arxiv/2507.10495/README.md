# Blow-Up Conditions for Systems of Higher-Order Differential Inequalities (`arXiv:2507.10495v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Example 2.2 (`konkov-shishkov.tex`, Section 2, `arXiv:2507.10495v1`) — Radial exponent in `u₂` when `ν₁ ≤ m₁` and `ν₁ + ν₂ ≤ m₁ + m₂`**:
   - **Note**: In Example 2.2, to show sharpness of the critical condition `ν₁ + ν₂ > m₁ + m₂` when `ν₁ + ν₂ ≤ m₁ + m₂` and `ν₁ ≤ m₁`, the text sets
     `u₁(x₁) = |x₁|^{m₁} exp(exp |x₁|)` and `u₂(x₁) = |x₁|^{m₂} exp((m₁ - ν₁ + m₂) |x₁|) exp(exp |x₁|)`.
     For large `|x₁|`, `∂^{m₁} u₁(x₁)` grows asymptotically like `|x₁|^{m₁} exp(m₁ |x₁| + exp |x₁|)`, whereas `|u₂(x₁)| log^{ν₁}(e + |u₂(x₁)|)` grows asymptotically like `|x₁|^{m₂} exp((m₁ + m₂) |x₁| + exp |x₁|)`. Whenever `m₂ ≥ 1`, the extra factor `exp(m₂ |x₁|)` causes the right-hand side of the first differential inequality `(1.2)` to exceed `a ∂^{m₁} u₁` for sufficiently large `|x₁|`, regardless of the constant `a > 0`.
   - **Formalized counterexample**: `Papers.arxiv_2507_10495.example_2_2_literal_formula_fails` in [`SharpnessCounterexample.lean`](Papers/arxiv_2507_10495/SharpnessCounterexample.lean) constructs an explicit non-negative smooth test function `φ ∈ C₀^∞(ℝⁿ)` supported near a large point `x₀ > 0` and proves that `(1.2)` fails for any `a₀ > 0` (illustrated for `m₁ = m₂ = 1`, `ν₁ = 0`, `ν₂ = 2`).
   - **Amended construction**: `Papers.arxiv_2507_10495.example_2_2_sharpness` in [`SharpnessCounterexample.lean`](Papers/arxiv_2507_10495/SharpnessCounterexample.lean) establishes the intended sharpness conclusion for all `n, m₁, m₂ ≥ 1` and `ν₁, ν₂ ≥ 0` with `ν₁ + ν₂ ≤ m₁ + m₂` by setting `c₁ = max(0, ν₁ - m₁)`, `c₂ = max(0, m₁ - ν₁)`, `u₁(x) = |x₁|^{m₁} exp(c₁ |x₁| + exp |x₁|)`, and `u₂(x) = |x₁|^{m₂} exp(c₂ |x₁| + exp |x₁|)`, where `(c₂ - c₁) + ν₁ = m₁` and `(c₁ - c₂) + ν₂ ≤ m₂` balance both differential inequalities simultaneously.

2. **Remark 2.1 (`konkov-shishkov.tex`, Section 2, `arXiv:2507.10495v1`) — Equation label cross-reference**:
   - **Note**: Remark 2.1 states that Theorem 2.2 and Corollary 2.2 remain valid with `m₁ ≥ n` replaced by `m₂ ≥ n` and condition `(2.1)` replaced by `(2.4)`. Here `(2.4)` is a typographical cross-reference for `(2.3)`: interchanging indices `1 ↔ 2` in Theorem 2.2 transforms `(2.1)` into the large-scale integrability condition `(2.3)`, whereas `(2.4)` is the small-scale divergence condition at `r → +0`.
   - **Formalized counterexample and corrected statement**: `Papers.arxiv_2507_10495.remark_2_1_literal_typo_counterexample` in [`ExamplesAndErrata.lean`](Papers/arxiv_2507_10495/ExamplesAndErrata.lean) exhibits a non-trivial weak solution (`u₁(x) = u₂(x) = exp(x₀)` for `n = 1`, `m₁ = m₂ = 2`, `f₁(ζ) = f₂(ζ) = ζ`, `λ₁ = λ₂ = μ₁ = μ₂ = 1`, `g_i = h_i = 1`) satisfying `m₂ ≥ n` and `(2.4)`. The intended swapped theorems with `(2.3)` are proved in `Papers.arxiv_2507_10495.theorem_2_2_symm` and `Papers.arxiv_2507_10495.corollary_2_2_symm` in [`MainTheorems.lean`](Papers/arxiv_2507_10495/MainTheorems.lean).

## Source & Attribution

- **Authors**: A. A. Kon'kov, A. E. Shishkov
- **Title**: *On bow-up conditions for systems of higher order differential inequalities*
- **e-Print**: [arXiv:2507.10495v1](https://arxiv.org/abs/2507.10495) (2025-07-14)
- **Original Source License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation of the mathematical definitions, lemmas, theorems, corollaries, and examples from `arXiv:2507.10495v1`. Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0, provided without warranties. No endorsement by the original authors is implied.

## Scope

This formalization covers all compiled mathematical definitions, a priori estimates, asymptotic lemmas, main blow-up theorems, corollaries, symmetry remarks, and applications in Sections 1–3 of `arXiv:2507.10495v1` (`konkov-shishkov.tex`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure & Source Correspondence

| Module | Source Reference (`arXiv:2507.10495v1`) | Main Declarations (`Papers.arxiv_2507_10495`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_10495.lean`](Papers/arxiv_2507_10495/) | Public export umbrella | Re-exports all formalization modules |
| [`Defs.lean`](Papers/arxiv_2507_10495/Defs.lean) | Section 1 (`(1.1)`–`(1.7)`), Section 2 (`(2.1)`, `(2.2)`, `(2.5)`), Section 3 (`(3.5)`, `(3.19)`) | `MultiIndex`, `multiIndexOrder`, `multiIndices`, `partialMultiIndex`, `IsCaratheodory`, `HasLinearCaratheodoryBound`, `IsConvexNonlinearity`, `IsWeakSolution`, `IsTrivialSolution`, `HasAsymptoticBounds`, `largeScaleIntegralFinite`, `smallScaleIntegralInfinite`, `criticalLargeScaleIntegralFinite`, `ballMeanNorm`, `ballNonlinIntegral` |
| [`CutoffAndApriori.lean`](Papers/arxiv_2507_10495/CutoffAndApriori.lean) | Section 3, Lemmas 3.1, 3.2, and 3.6 (`(3.1)`–`(3.4)`, `(3.17)`–`(3.18)`) | `unitBump`, `unitCutoff`, `annulusCutoff`, `exists_norm_iteratedFDeriv_annulusCutoff_le`, `lemma_3_1_left`, `lemma_3_1_right`, `lemma_3_2_left`, `lemma_3_2_right`, `lemma_3_6_left`, `lemma_3_6_right` |
| [`SlowVariation.lean`](Papers/arxiv_2507_10495/SlowVariation.lean) | Section 3, Lemma 3.3 (`(3.7)`), extension of `(1.4)` to `(0, ∞)`, non-triviality propagation, dyadic partition | `lemma_3_3_g`, `lemma_3_3_h`, `extendG`, `extendG_left_props`, `extendG_right_props`, `trivial_of_left_trivial`, `trivial_of_right_trivial`, `exists_ballMeanNorm_pos_of_nontrivial`, `exists_ballNonlinIntegral_pos_of_nontrivial`, `exists_pos_threshold_of_nontrivial`, `continuousOn_ballMeanNorm`, `continuousOn_ballNonlinIntegral`, `dyadic_radius_partition` |
| [`AsymptoticDecay.lean`](Papers/arxiv_2507_10495/AsymptoticDecay.lean) | Section 3, Lemmas 3.4 and 3.5 (`(3.8)`), `1 ↔ 2` symmetry | `HasLinearCaratheodoryBound.symm`, `IsWeakSolution.symm`, `HasAsymptoticBounds.symm`, `IsTrivialSolution.symm`, `tendsto_ballMeanNorm_left_of_largeScaleIntegralFinite`, `lemma_3_4`, `tendsto_ballMeanNorm_right_of_largeScaleIntegralFinite`, `lemma_3_5` |
| [`DyadicStep.lean`](Papers/arxiv_2507_10495/DyadicStep.lean) | Section 3, Lemma 3.7 proof (`(3.21)`) | `ballNonlinIntegral_monotoneOn`, `ballNonlinIntegral_le_of_le`, `tendsto_J2_div_rpow`, `tendsto_J1_div_rpow`, `dyadic_step_small_scale_bound` |
| [`DyadicIteration.lean`](Papers/arxiv_2507_10495/DyadicIteration.lean) | Section 3, Lemmas 3.7 and 3.8 (`(3.20)`, `(3.33)`) | `lemma_3_7`, `lemma_3_8` |
| [`MainTheorems.lean`](Papers/arxiv_2507_10495/MainTheorems.lean) | Section 2, Theorems 2.1–2.3, Corollaries 2.1–2.4, Remark 2.1 (`1 ↔ 2` variants) | `theorem_2_1`, `corollary_2_1`, `theorem_2_2`, `corollary_2_2`, `theorem_2_3`, `theorem_2_1_symm`, `corollary_2_1_symm`, `theorem_2_2_symm`, `corollary_2_2_symm`, `theorem_2_3_symm`, `corollary_2_3`, `corollary_2_4` |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2507_10495/ExamplesAndErrata.lean) | Section 2, Examples 2.1 & 2.2 (blow-up direction) and Remark 2.1 cross-reference note | `example_2_1_blowup`, `example_2_2_blowup`, `remark_2_1_literal_typo_counterexample` |
| [`SharpnessCounterexample.lean`](Papers/arxiv_2507_10495/SharpnessCounterexample.lean) | Section 2, Example 2.2 (`ν₁ + ν₂ ≤ m₁ + m₂` sharpness construction) | `isConvexNonlinearity_id_mul_log_rpow`, `example_2_2_sharpness`, `example_2_2_literal_formula_fails` |
