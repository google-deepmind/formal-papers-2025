# Formalization of *"On a comprehensive review of a proof of Löwner's theorem"* (`arXiv:2510.00121v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record a minor statement discrepancy encountered while formalizing Curt Healey,
*"On a comprehensive review of a proof of Löwner's theorem"* (`arXiv:2510.00121v2`,
`loewner_theorem_review.tex`).

### 1. Missing normalization `f(1) = 1` in the Section 4.4 derivative-at-`1` bound

* **Source location**: Section 4.4 ("Proof"), unnumbered Proposition and proof
  (`loewner_theorem_review.tex`, lines 993–1003, `arXiv:2510.00121v2`), citing F. Hansen, *"The
  fast track to Löwner's theorem"*, Linear Algebra Appl. 438 (2013), Corollary 4.7.
* **Statement in `arXiv:2510.00121v2`**:
  > *"Let $f : \mathbb{R}^{+} \to \mathbb{R}^{+}$ be an operator monotone function. Then
  > $0 \le f'(1) \le 1$."*
* **Note**:
  In the proof (line 998), the quotient derivative of $g(t) = t f(t)^{-1}$ is written with
  $(f'(t))^2$ in the denominator rather than $(f(t))^2$:
  $$g'(t) = (t f(t)^{-1})' = \frac{f(t) - t f'(t)}{(f(t))^2}.$$
  Evaluating $f'(1) + g'(1)$ therefore yields
  $$f'(1) + g'(1) = f'(1) + \frac{f(1) - f'(1)}{(f(1))^2},$$
  which equals $1$ in general only under the normalization $f(1) = 1$ (assumed in Hansen,
  Corollary 4.7, and satisfied by every $f \in P_1$ in the subsequent extreme-point lemmas of
  Section 4.4). Without $f(1) = 1$, positive scaling $f(t) = c t$ ($c > 1$) preserves positivity
  and operator monotonicity on $(0, \infty)$ while giving $f'(1) = c > 1$.
* **Formal counterexample on canonical carriers** (`Papers.arxiv_2510_00121.LoewnerTheorem`):
  * `Papers.arxiv_2510_00121.OperatorMonotone.counterexample_deriv_one_gt_one` and
    `Papers.arxiv_2510_00121.OperatorMonotone.not_forall_deriv_one_le_one_of_mapsTo_Ioi`: verify that `f(t) = 2 * t` is
    operator monotone on `Set.Ioi 0` across all unital `C⋆`-algebras and maps `Set.Ioi 0` into
    `Set.Ioi 0`, while `deriv (fun t : ℝ ↦ 2 * t) 1 = 2 > 1`.
* **Amended statements proved in Lean** (`Papers.arxiv_2510_00121.LoewnerTheorem`):
  * **Sharp unnormalized bound**: `Papers.arxiv_2510_00121.OperatorMonotone.deriv_nonneg_and_mul_deriv_le` proves
    `0 ≤ deriv f t ∧ t * deriv f t ≤ f t` for every `t > 0`, and
    `Papers.arxiv_2510_00121.OperatorMonotone.deriv_one_bounds_of_mapsTo_Ioi` proves `0 ≤ deriv f 1 ∧ deriv f 1 ≤ f 1` for
    every positive operator monotone function on `(0, ∞)`.
  * **Normalized bound (`f 1 = 1`)**: `Papers.arxiv_2510_00121.OperatorMonotone.deriv_one_add_deriv_mul_inv_one` proves
    `deriv f 1 + deriv (fun t ↦ t * (f t)⁻¹) 1 = 1`, and
    `Papers.arxiv_2510_00121.OperatorMonotone.deriv_one_mem_Icc_of_map_one` (along with
    `Papers.arxiv_2510_00121.OperatorMonotone.deriv_one_mem_Icc_of_mem_posOpMonotoneNormalizedSet`) proves
    `deriv f 1 ∈ Set.Icc (0 : ℝ) 1` whenever `f 1 = 1`, matching all downstream uses on `P₁`.

## Source & Attribution

* **Title**: *On a comprehensive review of a proof of Löwner's theorem*
* **Author**: Curt Healey (Department of Mathematics, Faculty of Science, University of Malta)
* **Copyright**: Copyright © 2025 Curt Healey, retained under the Creative Commons license below.
* **Source**: [https://arxiv.org/abs/2510.00121](https://arxiv.org/abs/2510.00121) (formalized version: `arXiv:2510.00121v2`, dated 4 October 2025)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2510_00121/`, `Papers/arxiv_2510_00121.lean`, and the accompanying `README.md` files are an AI-generated formalization adapted from `arXiv:2510.00121v2`, translating its definitions, lemmas, propositions, corollaries, and theorems into machine-checked Lean 4 proofs. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This directory formalizes Sections 2, 3, and 4 of `arXiv:2510.00121v2` in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with all declarations scoped inside `namespace Papers.arxiv_2510_00121` (`.Choquet` and `.OperatorMonotone`), zero `sorry`s, zero custom axioms, and zero external unproven hypotheses. (Section 1 of the preprint is an informal survey motivating Kubo–Ando operator connections and states no standalone numbered proofs.)

All operator-algebraic notions (`OperatorMonotone.IsOperatorMonotoneOn`, `OperatorMonotone.IsOperatorConvexOn`, `OperatorMonotone.IsOperatorConcaveOn`) are formulated via Mathlib's continuous functional calculus `cfc` across arbitrary unital `C⋆`-algebras alongside their finite-order counterparts (`OperatorMonotone.IsOperatorMonotoneOrderOn`, `OperatorMonotone.IsOperatorConvexOrderOn`, `OperatorMonotone.IsOperatorConcaveOrderOn`) on `n × n` complex Hermitian matrices `Matrix (Fin n) (Fin n) ℂ`.

One minor statement discrepancy in the unnumbered Proposition of Section 4.4 (`0 ≤ f'(1) ≤ 1` stated without the `f(1) = 1` normalization of Hansen's Corollary 4.7) is recorded in `## Formalization Notes` alongside a machine-checked counterexample (`f(t) = 2t`), the sharp unnormalized inequality `0 ≤ f'(1) ≤ f(1)`, and the normalized bound `0 ≤ f'(1) ≤ 1` for `f(1) = 1`.

## Section-to-Module Guide

| Paper section | Lean module | Principal formalized results |
|:--- |:--- |:--- |
| Section 2 (`Choquet Theory`, lines 208–363) | `Papers.arxiv_2510_00121.ChoquetTheory` | Carathéodory's theorem (`Choquet.exists_finset_card_le_succ_mem_convexHull`), Minkowski's theorem (`Choquet.convexHull_extremePoints_eq`), uniform continuity & separability of `C(X)` on compact metric spaces, upper-envelope properties (`Choquet.upperEnvelope`), continuous strictly convex functions (`Choquet.exists_continuous_strictConvexOn`), Borel measurability of `Ext(X)` (`Choquet.measurableSet_extremePoints_subtype`), and Choquet's representation theorem (`Choquet.choquet_theorem`). |
| Section 3 (`Core Definitions`, lines 364–635) | `Papers.arxiv_2510_00121.Defs` | First and second divided differences (`OperatorMonotone.firstDividedDiff`, `OperatorMonotone.secondDividedDiff`, `OperatorMonotone.firstDividedDiffMatrix`), the transformation `L_{t₁} f` (`OperatorMonotone.loewnerTransform`), and finite-order / `C⋆`-algebra operator monotonicity, convexity, and concavity predicates. |
| Section 3.1 (`Operator Monotone and Operator Convex functions`, lines 378–612) | `Papers.arxiv_2510_00121.OperatorMonotone` | Spectral convexity of convex combinations, local continuity of order-`2` operator monotone functions, Hansen's `2 × 2` unitary dilation theorem (`OperatorMonotone.IsOperatorMonotoneOrderOn.isOperatorConcaveOrderOn_Ioi`), Bendat–Sherman finite-order characterizations (`OperatorMonotone.isOperatorMonotoneOn_Ioo_iff_forall_order`, `OperatorMonotone.isOperatorConvexOn_Ioo_iff_forall_order`), `C⋆`-algebra operator concavity on `(0, ∞)` (`OperatorMonotone.IsOperatorMonotoneOn.isOperatorConcaveOn_Ioi`), pointwise limit closure, and operator monotonicity of `x ↦ -x⁻¹`. |
| Section 3.2, Part 1 (`Divided Differences & Matrix Calculus`, lines 613–640, 780–786) | `Papers.arxiv_2510_00121.DividedDifferences` | Hermite–Genocchi integral formulas (`OperatorMonotone.firstDividedDiff_eq_integral`, `OperatorMonotone.secondDividedDiff_eq_double_integral`), `C¹` smoothness of `L_{t₁} f`, full `S₃` symmetry and repeated-node limits of `Δ²f`, entrywise matrix derivatives, and Schur-product positivity (`OperatorMonotone.posSemidef_hadamard`). |
| Section 3.2, Part 2 (`Matrix Chain Rules`, lines 642–657) | `Papers.arxiv_2510_00121.MatrixChainRule` | Daleckii–Krein first and second matrix chain rules along `C¹` and `C²` Hermitian paths (`OperatorMonotone.contDiffOn_one_cfc_comp`, `OperatorMonotone.deriv_cfc_comp`, `OperatorMonotone.contDiffOn_two_cfc_comp`, `OperatorMonotone.deriv_deriv_cfc_comp`). |
| Section 3.2, Part 3 (`Divided-Difference Matrix Criteria`, lines 660–793) | `Papers.arxiv_2510_00121.LoewnerMatrix` | Löwner's matrix monotonicity theorem (`OperatorMonotone.isOperatorMonotoneOrderOn_iff_posSemidef_firstDividedDiffMatrix`), segment second-derivative positivity, arrow-perturbation positivity of `[Δ²f(t_i, t_j, t₁)]` (`OperatorMonotone.posSemidef_secondDividedDiffMatrix_of_isOperatorConvexOrderOn`), and finite-order monotonicity of `L_{t₁} f`. |
| Section 4.2, Part 1 (`Smooth Mollifiers`, lines 823–858) | `Papers.arxiv_2510_00121.Mollifier` | Smooth unit mollifiers (`OperatorMonotone.IsSmoothUnitMollifier`, `OperatorMonotone.standardMollifier`), interval regularisation differentiability (`OperatorMonotone.hasDerivAt_intervalRegularisation`, `OperatorMonotone.contDiffOn_top_intervalRegularisation`), shifted half-line smooth approximations (`OperatorMonotone.halfLineSmoothApprox`), and `C¹` regularity of differentiable concave functions. |
| Section 3.2 Conclusion & Section 4.2, Part 2 (`Regularisation`, lines 795–800, 860–885) | `Papers.arxiv_2510_00121.Regularisation` | `C⋆`-algebra operator monotonicity of `L_{t₁} f` for `C²` operator convex `f` (`OperatorMonotone.isOperatorMonotoneOn_Ioo_loewnerTransform_of_isOperatorConvexOn`), differentiability of operator monotone functions on `(0, ∞)` and operator monotonicity of `-L_{t₁} f` (`OperatorMonotone.differentiableOn_and_isOperatorMonotoneOn_neg_loewnerTransform_of_isOperatorMonotoneOn`), and `C^∞` operator monotone approximation (`OperatorMonotone.exists_contDiffOn_top_isOperatorMonotoneOn_tendsto`). |
| Section 4.3 (`Topology of P₁`, lines 887–968) | `Papers.arxiv_2510_00121.LoewnerTopology` | Right-hand limit `f(0+)` and Barry Simon's growth and local Lipschitz bounds, pointwise evaluation seminorm neighborhoods on `ℝ → ℝ`, and convexity, compactness, metrizability, and Borel measurability of `P₁` (`OperatorMonotone.metrizable_isCompact_convex_posOpMonotoneNormalizedSet`, `OperatorMonotone.metrizable_isCompact_convex_posOpMonotoneNormalizedIoi`). |
| Sections 4.1 & 4.4 (`Löwner's Theorem`, lines 803–821, 970–1071) | `Papers.arxiv_2510_00121.LoewnerTheorem` | Operator monotone inversion transforms (`OperatorMonotone.several_operator_monotone_functions`), sharp and normalized derivative bounds at `1`, `2 × 2` divided-difference determinant inequality and boundary rigidity, complete extreme-point characterization of `P₁` (`OperatorMonotone.mem_extremePoints_posOpMonotoneNormalizedSet_iff`), Löwner's integral representation theorem, converse, probability-measure criterion, and measure uniqueness (`OperatorMonotone.loewner_theorem`), plus concrete extreme and non-extreme witnesses (`OperatorMonotone.harmonicMean_loewner_witness`, `OperatorMonotone.arithmeticMean_loewner_witness`). |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2510_00121'
```
