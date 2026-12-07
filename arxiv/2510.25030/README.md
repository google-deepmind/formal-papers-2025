# Bounded Ratios for Lorentzian Matrices (`arXiv:2510.25030v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bounded ratios for Lorentzian matrices* by Daoji Huang, June Huh, Daniel Soskin, and Botong Wang (`arXiv:2510.25030v3`, source file `BoundedRatios_revision.tex`).

## Source & Attribution

- **Title**: *Bounded ratios for Lorentzian matrices*
- **Author(s)**: Daoji Huang, June Huh, Daniel Soskin, Botong Wang
- **Copyright**: Copyright © 2026 Daoji Huang, June Huh, Daniel Soskin, Botong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25030 (`arXiv:2510.25030v3`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 1.10 (`NormalizedBoundedRatioAtMostTwoConjecture` in [`Defs.lean`](Papers/arxiv_2510_25030/Defs.lean)) and Conjecture 5.5 (`RankTwoSubtractionFreeConjecture` in [`Defs.lean`](Papers/arxiv_2510_25030/Defs.lean)) are formalized as `Prop` definitions passed explicitly as hypotheses where assumed (e.g., `normalizedBoundedRatioAtMostTwoConjecture_iff_primitive` in [`SmallDimAndConjecture.lean`](Papers/arxiv_2510_25030/SmallDimAndConjecture.lean) and `optimalConst_rankTwo_le_two_zpow_of_subtractionFree` in [`RankTwo.lean`](Papers/arxiv_2510_25030/RankTwo.lean)).

## Verification Scope

All definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 1–5 of `arXiv:2510.25030v3` (`BoundedRatios_revision.tex`) are formalized inside `namespace Papers.arxiv_2510_25030` and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Open conjectures**: Conjecture 1.10 (`NormalizedBoundedRatioAtMostTwoConjecture`) and Conjecture 5.5 (`RankTwoSubtractionFreeConjecture`) are formalized as `Prop` definitions rather than axioms. For Conjecture 1.10, we prove the reduction to primitive bounded ratios and verify the conjecture unconditionally for all `n ≤ 5` (noting, as in the `v3` footnote, later counterexamples for general `n` in `[BaldiKummer]` and `[Zhou]`). For Conjecture 5.5, we prove the `n = 3` subtraction-free identity and prove that the conjecture implies `f_{𝕃_n^+(2)}(α) ≤ 2^{∑_i α_{ii}}` for integral bounded ratios.
- **Enumerative and computational remarks**: The paper's introduction mentions `S_n`-orbit counts of primitive bounded ratios (`1, 1, 2, 4, 36, 2169` for `n = 3, …, 8`) and Section 5 mentions computer checks of Conjecture 5.5 for `n ≤ 6` without proof; the formalization proves the exact `3`, `12`, and `40` primitive ray classifications for `n = 3, 4, 5`, the two `n = 6` hypermetric inequalities (`h₁`, `h₂`), Conjecture 1.10 for `n ≤ 5`, and the `n = 3` subtraction-free identity.
- **Alignment with `v3`**: In `arXiv:2510.25030v3` (`BoundedRatios_revision.tex`), the authors updated the Example 1.4 `3 × 3` witness matrix (`triangular_witness_three`), the two-sided multiplicative Hausdorff bound in Corollary 3.4 and Lemma 3.5 (`finite_hausdorff_triangular_two_zero`, `boundedRatios_eq_of_two_sided_bound`), and Proposition 4.1 on `Δ_3^+(𝕋_p)` (`triangular_p_three_optimalReducedConst_three`). The formalization matches `v3` throughout, with one remaining standing-hypothesis note on Corollary 1.7 documented under [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source Correspondence |
| :--- | :--- | :--- |
| [`Papers/arxiv_2510_25030.lean`](Papers/arxiv_2510_25030/) | Root export umbrella | `arXiv:2510.25030v3` |
| [`Defs.lean`](Papers/arxiv_2510_25030/Defs.lean) | `IsLorentzian`, `boundedRatios`, `optimalConst`, `IsPrimitiveRatio`, `cutCone`, `dualCutCone`, `posTriangularSet`, ratio vectors, Conjectures 1.10 & 5.5 | Sections 1 & 5 |
| [`LorentzianMatrix.lean`](Papers/arxiv_2510_25030/LorentzianMatrix.lean) | Hyperplane nonpositivity, signature equivalence, congruence/scaling/submatrix invariance, `2×2`/`3×3`/`4×4` minor conditions, density of `𝕃_n^+` | Sections 1 & 2 |
| [`BoundedRatios.lean`](Papers/arxiv_2510_25030/BoundedRatios.lean) | Log-convexity & homogeneity of `optimalConst`, two-sided & uniform Hausdorff invariance (Lemma 3.5), torus scaling, balancing, bijection `BR(X) ≃ \underline{BR}(X)`, denominator clearing | Sections 1 & 3 (Lemma 3.5) |
| [`PentagonalLemmas.lean`](Papers/arxiv_2510_25030/PentagonalLemmas.lean) | Witness `M(t)`, congruence factors, Lemmas 2.1–2.3, hard 6-variable inequality & counterexample | Section 2 (Lemmas 2.1–2.3) |
| [`Pentagonal.lean`](Papers/arxiv_2510_25030/Pentagonal.lean) | Pentagonal inequality & optimality of `4` (Theorem A parts 1–2), degenerate factorizations, Proposition 2.4 (`Δ_5^+(𝕋_p)`) | Theorem A & Section 2 |
| [`PlanarMixedVolumeExample.lean`](Papers/arxiv_2510_25030/PlanarMixedVolumeExample.lean) | Lorentzianity of planar mixed-volume matrices, equiangular area–perimeter–width inequality (`cauchyPerimeter`, `TauCeti.perimeter`, Hausdorff `μHE[1]`), unit-disk witness | Section 1 (Planar mixed-volume example) |
| [`TreeMetrics.lean`](Papers/arxiv_2510_25030/TreeMetrics.lean) | Proposition 3.1 (`Δ_n(𝕋_0) ⊆ 𝕃_n ⊆ Δ_n(𝕋_2)`), `δ`-hyperbolic metrics, phylogenetic tree metrics, Lemma 3.2 | Section 3 (Prop. 3.1, Lemma 3.2) |
| [`HyperbolicCutCone.lean`](Papers/arxiv_2510_25030/HyperbolicCutCone.lean) | Gromov tree approximation (Proposition 3.3), two-sided multiplicative Hausdorff bound (Corollary 3.4), Theorem B (`\underline{BR}(𝕃_n^+) = Cut_n^∨`), `BR(𝕃_n^+)` integral FG, integer hypermetric criterion + sharpness witness | Theorem B, Corollary 1.7, Section 3 (Prop. 3.3, Cor. 3.4) |
| [`LowDimExamples.lean`](Papers/arxiv_2510_25030/LowDimExamples.lean) | `n = 2` cone & primitive generator, `n = 3` simplicial cone, optimal constants `1` & `2`, `v3` witness family `![![ε, 1, 1], ![1, ε, 1], ![1, 1, 2 / (1 + ε)]]` | Examples 1.3 & 1.4 |
| [`EntropyThree.lean`](Papers/arxiv_2510_25030/EntropyThree.lean) | Theorem C (constant `1` on/inside inscribed circle and entropy formula outside) and Proposition 4.1 (`triangular_p_three_optimalReducedConst_three` on `Δ_3^+(𝕋_p)` and general `n ≥ 3` extension) | Theorem C & Section 4 (Prop. 4.1) |
| [`RankTwo.lean`](Papers/arxiv_2510_25030/RankTwo.lean) | Quadratic factorization & `2×2` minor rank-`2` criterion (Lemmas 5.1–5.2), nonnegative linear-product parametrization (Prop. 5.3), `BR(𝕃_n^+) = BR(𝕃_n^+(2))` (Prop. 5.4), coordinate-sum negativity, `n = 3` subtraction-free identity & rank-2 bound under Conj. 5.5 | Sections 1 & 5 |
| [`PentagonalCone.lean`](Papers/arxiv_2510_25030/PentagonalCone.lean) | `n = 4` cone generation and vertex-edge peeling (`CutSB5`) on `Cut_5^∨` | Section 1 & Theorem A part 3 |
| [`PentagonalRays.lean`](Papers/arxiv_2510_25030/PentagonalRays.lean) | `40`-ray set `fortyRaysFive`, cardinality `40`, `BR(𝕃_5^+)` cone generation (Theorem A part 3) | Theorem A part 3 |
| [`PrimitiveRatios.lean`](Papers/arxiv_2510_25030/PrimitiveRatios.lean) | General AF optimality `1`, finite primitive generation & finiteness of `IsPrimitiveRatio`, `12` extremal & primitive rays for `n = 4` | Section 1 |
| [`FiveDimRays.lean`](Papers/arxiv_2510_25030/FiveDimRays.lean) | Extremality of `fortyRaysFive`, `n = 5` primitivity classification, non-primitivity/non-extremality of AF ratios on `𝕃_5^+` | Section 1 |
| [`SmallDimAndConjecture.lean`](Papers/arxiv_2510_25030/SmallDimAndConjecture.lean) | `n = 6` hypermetric ratios (`h₁`, `h₂`), general triangular bound `≤ 2`, Conjecture 1.10 reduction to primitive ratios and proof for `n ≤ 5` | Section 1 & Conjecture 1.10 |

## Key Declarations

- **Lorentzian Matrices & Invariance**: [`IsLorentzian`](Papers/arxiv_2510_25030/Defs.lean), [`isLorentzian_iff_exists_linearMap_nonpos`](Papers/arxiv_2510_25030/LorentzianMatrix.lean), [`IsLorentzian.exists_posLorentzian_tendsto`](Papers/arxiv_2510_25030/LorentzianMatrix.lean)
- **Theorem A & Planar Example**: [`pentagonal_inequality`](Papers/arxiv_2510_25030/Pentagonal.lean), [`optimalConst_pentagonalRatio_eq_four`](Papers/arxiv_2510_25030/Pentagonal.lean), [`boundedRatios_posLorentzian_five_eq_cone`](Papers/arxiv_2510_25030/PentagonalRays.lean), [`planar_area_mul_perimeter_le_of_equiangular`](Papers/arxiv_2510_25030/PlanarMixedVolumeExample.lean), [`planar_area_mul_perimeter_le_equilateral`](Papers/arxiv_2510_25030/PlanarMixedVolumeExample.lean)
- **Theorem B**: [`reducedBoundedRatios_posLorentzian_eq_dualCutCone`](Papers/arxiv_2510_25030/HyperbolicCutCone.lean), [`reducedBoundedRatios_posTriangular_eq_dualCutCone`](Papers/arxiv_2510_25030/HyperbolicCutCone.lean), [`boundedRatios_posLorentzian_integral_fg`](Papers/arxiv_2510_25030/HyperbolicCutCone.lean), [`boundedRatios_posLorentzian_fg`](Papers/arxiv_2510_25030/HyperbolicCutCone.lean)
- **Theorem C & Proposition 4.1**: [`entropyOptimalConst_eq_one_of_circle`](Papers/arxiv_2510_25030/EntropyThree.lean), [`entropyOptimalConst_formula`](Papers/arxiv_2510_25030/EntropyThree.lean), [`triangular_p_three_optimalReducedConst_three`](Papers/arxiv_2510_25030/EntropyThree.lean)
- **Low-Dimensional & Primitive Classifications (`n = 2..5`) & `n = 6` Hypermetric Ratios**: [`isPrimitiveRatio_posLorentzian_two_iff`](Papers/arxiv_2510_25030/LowDimExamples.lean), [`isPrimitiveRatio_posLorentzian_three_iff`](Papers/arxiv_2510_25030/LowDimExamples.lean), [`twelveRaysFour_extremal`](Papers/arxiv_2510_25030/PrimitiveRatios.lean), [`isPrimitiveRatio_posLorentzian_four_iff`](Papers/arxiv_2510_25030/PrimitiveRatios.lean), [`fortyRaysFive_extremal`](Papers/arxiv_2510_25030/FiveDimRays.lean), [`isPrimitiveRatio_posLorentzian_five_iff`](Papers/arxiv_2510_25030/FiveDimRays.lean), [`hypermetric_six_h1_inequality`](Papers/arxiv_2510_25030/SmallDimAndConjecture.lean), [`hypermetric_six_h2_inequality`](Papers/arxiv_2510_25030/SmallDimAndConjecture.lean)
- **Rank-2 Lorentzian Matrices & Open Conjectures**: [`isLorentzian_and_rank_le_two_iff_exists_nonneg_linearProdPoly`](Papers/arxiv_2510_25030/RankTwo.lean), [`reducedBoundedRatios_posLorentzian_eq_rankTwo`](Papers/arxiv_2510_25030/RankTwo.lean), [`optimalReducedConst_le_two_of_le_five`](Papers/arxiv_2510_25030/SmallDimAndConjecture.lean), [`optimalConst_rankTwo_le_two_zpow_of_subtractionFree`](Papers/arxiv_2510_25030/RankTwo.lean)

## Formalization Notes

Formalization target: *Bounded ratios for Lorentzian matrices* by Daoji Huang, June Huh, Daniel Soskin, and Botong Wang (`arXiv:2510.25030v3`, compiled source `BoundedRatios_revision.tex`).

- **Section 1, Corollary 1.7 (`BoundedRatios_revision.tex:419-427`, `arXiv:2510.25030v3`)**: The statement inside the corollary environment (`BoundedRatios_revision.tex:425-427`) says "If $\sum_{i=1}^n h_i = 1$, the vector $(h_i h_j)_{1 \le i < j \le n}$ is a reduced bounded ratio on $\mathbb{L}_n^+$", inheriting the standing integrality condition $h = (h_i)_{1 \le i \le n} \in \mathbb{Z}^n$ from the immediately preceding display (`BoundedRatios_revision.tex:419`, citing Deza–Laurent, Chapter 28). In the formalization, `hypermetric_int_mem_dualCutCone`, `hypermetric_int_mem_reducedBoundedRatios` ([`HyperbolicCutCone.lean`](Papers/arxiv_2510_25030/HyperbolicCutCone.lean)), and `hypermetricRatio_mem_boundedRatios` ([`SmallDimAndConjecture.lean`](Papers/arxiv_2510_25030/SmallDimAndConjecture.lean)) take `h : Fin n → ℤ`, while `hypermetric_real_counterexample` ([`HyperbolicCutCone.lean`](Papers/arxiv_2510_25030/HyperbolicCutCone.lean)) confirms that integrality is necessary ($h = (1/2, 1/2, 0)$ satisfies $\sum h_i = 1$ yet $(h_i h_j)_{i < j}$ fails the cut-cone inequality for $\delta(\{0\})$).
