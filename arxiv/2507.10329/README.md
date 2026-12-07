# Computing the Probability of Intersection (`arXiv:2507.10329`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Section (2.6), Lemma (2.6): Non-strict product Markov inequality on null events

- **Source location**: `markov.tex`, lines 222–235, Section `(2.6)`, Lemma `(2.6)` (`arXiv:2507.10329`).
- **Note**: For probability spaces $(\Omega_1, \mathbf{P}_1)$ and $(\Omega_2, \mathbf{P}_2)$, product measure $\mathbf{P} = \mathbf{P}_1 \times \mathbf{P}_2$, and an event $A \subset \Omega_1 \times \Omega_2$, Lemma (2.6) states that for every $\tau \ge 1$,
  $$\mathbf{P}_1\bigl(\omega_1 : \mathbf{P}_2(A_{\omega_1}) \ge \tau \mathbf{P}(A)\bigr) \le \tau^{-1}.$$
  When $\mathbf{P}(A) = 0$ and $\tau > 1$, both sides of the inequality $\mathbf{P}_2(A_{\omega_1}) \ge \tau \mathbf{P}(A)$ vanish for $\mathbf{P}_1$-almost every $\omega_1$ (in particular, identically on $A = \emptyset$). The set $\{\omega_1 \in \Omega_1 : \mathbf{P}_2(A_{\omega_1}) \ge \tau \mathbf{P}(A)\}$ therefore has $\mathbf{P}_1$-measure $1 > \tau^{-1}$.
- **Formalized counterexample**: `Papers.arxiv_2507_10329.exists_not_barvinok_prodMarkov_ge` in `Papers/arxiv_2507_10329/Preliminaries.lean` (built on `MeasureTheory.exists_not_prodMarkov_ge_of_measure_eq_zero` in `PaperLib/Probability/Independence/ProductCoords.lean`) exhibits the uniform product space $\Omega_1 = \Omega_2 = \mathrm{Bool}$, $A = \emptyset$, and $\tau = 2$, yielding $2^{-1} < 1$.
- **Amended statements**: Three valid formulations are proved in `Papers/arxiv_2507_10329/Preliminaries.lean` (wrapping `PaperLib.Probability.Independence.ProductCoords`):
  1. `prob_slice_ge_mul_le_inv_of_pos`: retains the non-strict inequality $\ge$ under the additional hypothesis $0 < \mathbf{P}(A)$.
  2. `prob_slice_gt_mul_le_inv`: replaces $\ge$ by the strict inequality $\mathbf{P}_2(A_{\omega_1}) > \tau \mathbf{P}(A)$, which holds unconditionally for all measurable $A$ and $\tau \ge 1$.
  3. `prob_slice_ge_le_inv_of_lt`: replaces $\tau \mathbf{P}(A)$ by a positive threshold $c > 0$ satisfying $\mathbf{P}(A) < c / \tau$, giving $\mathbf{P}_1(\omega_1 : \mathbf{P}_2(A_{\omega_1}) \ge c) \le \tau^{-1}$. This fixed-threshold form is what Section `(3.5)` at `(3.5.4)` actually requires and is applied in `Papers/arxiv_2507_10329/ZeroFreeInduction.lean`.

## Source & Attribution

- **Title**: *Computing the probability of intersection*
- **Author(s)**: Alexander Barvinok
- **Copyright**: Copyright © 2026 Alexander Barvinok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10329 (`arXiv:2507.10329v3`); DOI: https://doi.org/10.1017/s0963548326100492; Combinatorics, Probability and Computing (Rank #101)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, intermediate lemmas, propositions, main theorems, and examples in Alexander Barvinok's *Computing the probability of intersection* (`markov.tex`, `arXiv:2507.10329`). All declarations live inside `namespace Papers.arxiv_2507_10329`, contain zero `sorry`s, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two formalization notes apply (see also `## Formalization Notes`):

1. **Section (2.6) product-space Markov inequality (`## Formalization Notes`)**: The non-strict inequality in Lemma (2.6) fails on probability-zero events for `τ > 1`; the formalization supplies a concrete counterexample (`exists_not_barvinok_prodMarkov_ge`) and proves three repaired variants (`prob_slice_ge_mul_le_inv_of_pos`, `prob_slice_gt_mul_le_inv`, and `prob_slice_ge_le_inv_of_lt`), using the positive fixed-threshold variant in the inductive proof of Theorem (2.3).
2. **Example (1.3) standing hypothesis `5 ≤ Δ`**: Following Theorem (1.2), `example_integerPoints_approx` makes explicit the standing condition `5 ≤ Δ` ensuring `(3 * Δ)^{-3 * μ_i}` satisfies the zero-freeness criterion.

## Section-to-Module Mapping

| Paper Section / Statement | Lean Module | Key Declarations |
|---|---|---|
| Section (1.1), `(1.1.1)`–`(1.1.2)` | `Papers/arxiv_2507_10329/Preliminaries.lean` | `measureReal_iInter_compl_eq_one_sub`, `measureReal_iInter_compl_eq_prod_of_iIndepSet` |
| Section (1.2), coordinate-lumping (`≤ 2^Δ`) | `Papers/arxiv_2507_10329/Preliminaries.lean` | `exists_coordLump_card_le_two_pow` |
| Section (1.2), `(1.2.4)` symmetric sums `σ_k` | `Papers/arxiv_2507_10329/IntersectionPoly.lean` | `intersectionSymmSum`, `intersectionSymmSum_zero` |
| Theorem (1.2), `(1.2.1)`–`(1.2.4)` | `Papers/arxiv_2507_10329/MainTheorem.lean` | `approxInterLogOrder`, `approxInterLogOrder_le`, `approxInterLogPoly`, `approxInterLogPoly_totalDegree_le`, `approx_log_iInter_compl`, `exists_poly_approx_log_iInter_compl`, `relative_approx_iInter_compl` |
| Example (1.3), `(1.3.1)`–`(1.3.2)` | `Papers/arxiv_2507_10329/IntegerPointsExample.lean` | `uniformFinMeasure`, `polyInCubeEvent`, `integerPointsInCubeCount`, `integerPointsInCubeSet`, `natCard_integerPointsInCubeSet_eq`, `integerPointsInCubeCount_eq`, `inter_polyInCubeEvents_essentialCoord_card_le`, `example_integerPoints_approx`, `exists_nontrivial_barvinok_main_witness` |
| Section (1.4), `(1.4.1)`–`(1.4.2)` LLL comparison | `Papers/arxiv_2507_10329/Preliminaries.lean` | `measureReal_iInter_compl_ge_of_shareCoord`, `barvinok_condition_implies_lovasz` |
| Section (2.1), `(2.1.1)`–`(2.1.2)` polynomial `p(z)` | `Papers/arxiv_2507_10329/IntersectionPoly.lean` | `intersectionPoly`, `iteratedDeriv_intersectionPoly_zero`, `intersectionPoly_eval_complex_eq_integral`, `intersectionPoly_eval_one` |
| Section (2.2), zero-free polynomial bridge | `Papers/arxiv_2507_10329/IntersectionPoly.lean`, `MainTheorem.lean` | `norm_one_sub_mul_indicator_le`, `coordConflictGraph_one_sub_mul_indicator_le`, `intersectionPoly_ne_zero_of_infDist_le`, `intersectionPoly_ne_zero_unitIntervalNbhd` |
| Theorem (2.3), `(2.3.1)`–`(2.3.2)` | `Papers/arxiv_2507_10329/ZeroFreeInduction.lean` | `zero_free_prod_integral_ne_zero`, `zero_free_prod_integral_ne_zero_of_le` |
| Lemmas (2.4)–(2.5), cone & perturbation bounds | `Papers/arxiv_2507_10329/Preliminaries.lean` | `cone_integral_lower_bound`, `perturbation_angle_le` |
| Lemma (2.6), product Markov formalization note & repairs | `Papers/arxiv_2507_10329/Preliminaries.lean` | `exists_not_barvinok_prodMarkov_ge`, `prob_slice_ge_mul_le_inv_of_pos`, `prob_slice_gt_mul_le_inv`, `prob_slice_ge_le_inv_of_lt` |
| Sections (3.1)–(3.4), invariant, remarks, base case | `Papers/arxiv_2507_10329/InductionBase.lean`, `Preliminaries.lean` | `CoordSupportBound`, `BarvinokFnHypothesis`, `StatementI`, `StatementII`, `remark_angle_replace_{one,finset,tail}`, `base_case_statement{I,II}`, `trivial_step_statement{I,II}` |
| Sections (3.5)–(3.7), general induction step | `Papers/arxiv_2507_10329/ZeroFreeInduction.lean`, `Preliminaries.lean` | `general_step_statementI`, `general_step_statementII`, `induction_statementI_and_II` |
| Section (4.1), `(4.1.1)` polymer factorization | `Papers/arxiv_2507_10329/IntersectionPoly.lean` | `polymerWeight`, `intersectionPoly_eval_complex_eq_sum_polymerWeight`, `indepSet_biInter_of_compatible`, `polymerWeight_eq_prod_of_compatible`, `polymerWeight_biUnion_of_pairwise_compatible` |

## Reusable Library Modules

The formalization builds directly on canonical shared carriers and textbook prerequisites in `PaperLib`:

- `PaperLib.Analysis.Complex.ConeIntegral`: complex vector-cone integral and perturbation angle bounds.
- `PaperLib.Analysis.Complex.ZeroFreePoly.Neighborhood`: `[0, 1] ⊂ ℂ`, `Complex.unitIntervalNbhd`, and simple connectedness.
- `PaperLib.Analysis.Complex.ZeroFreePoly.ConformalMap`: polynomial conformal map of `[0, 1]` onto the unit disk.
- `PaperLib.Analysis.Complex.ZeroFreePoly.LogApprox`: quantitative rational polynomial approximation of `log p(1)` for polynomials zero-free on a neighborhood of `[0, 1]`.
- `PaperLib.Probability.Combinatorics.LovaszLocalLemma`: asymmetric Lovász Local Lemma on dependency digraphs.
- `PaperLib.Probability.Independence.ProductCoords`: essential coordinates, coordinate conflict graphs, coordinate slicing, Fubini product splitting, coordinate lumping, and product-space Markov inequalities.
