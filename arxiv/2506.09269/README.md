# Straight-line Orthogonal Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hong Duc Bui, *Straight-line Orthogonal Drawing of Complete
Ternary Tree Requires $O(n^{1.032})$ Area* (`arXiv:2506.09269`), proving both the headline
$O(n^{1.032})$ area upper bound for straight-line orthogonal drawings of complete ternary trees
$T_l$ (with $n = (3^l - 1)/2$ nodes) and the $\Omega(n^{1.031})$ area lower bound for all
subtree-separated drawings, completely unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Straight-line Orthogonal Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area*
- **Author(s)**: Hong Duc Bui
- **Copyright**: Copyright © 2025 Hong Duc Bui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09269 (`arXiv:2506.09269v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The Section 5 limiting-curve
  conjecture is formalized as an explicit `Prop` definition
  `Papers.arxiv_2506_09269.LimitingCurveConjecture` (no theorem assumes it; all area bounds are
  unconditional under standard Lean axioms).

## Upstream Reuse

This formalization builds directly on canonical upstream carriers and theory:

- `CslibFrontier.Foundations.Geometry.Orthogonal`: discrete integer grid points
  `Cslib.Orthogonal.Point`, real embeddings `Cslib.Orthogonal.realPoint`, closed line segments
  `Cslib.Orthogonal.segment`, `Cslib.Orthogonal.AxisAligned`, and segment characterization lemmas
  (`mem_segment_bounds`, `mem_horizontal`, `mem_vertical`, `realPoint_mem_segment_iff`).
- `Mathlib.Order.UpperLower.Closure` and `Mathlib.Order.UpperLower.CompleteLattice`:
  `UpperSet (ℝ × ℝ)`, `upperClosure`, and `UpperSet.map`, whose order `A ≤ B ↔ (B : Set _) ⊆ A`
  matches the paper's reverse inclusion order (`main.tex:324-326`) directly.
- `Mathlib.Combinatorics.SimpleGraph.Basic` and `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`:
  graph structure and walk connectivity on `TernaryNode l`.
- `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`,
  `Mathlib.Analysis.MeanInequalities`, and `Mathlib.Analysis.Asymptotics.Defs`: certified bounds
  for `Real.log 2` and `Real.log 3`, weighted AM–GM for `softmax_convex`, Taylor series bounds for
  `Real.exp`, and `=O[Filter.atTop]` asymptotic notation.

## Module Overview

- `Papers/arxiv_2506_09269.lean`: Root umbrella module re-exporting all submodules.
- `Papers/arxiv_2506_09269/Defs.lean`: Complete ternary trees `T_l`, straight-line orthogonal
  drawings, subtree separation, empty top ray, middle-line and vertical symmetry predicates,
  `TreeFits`, `IsParetoOptimal`, minimum area functionals (`minSubtreeSepArea`,
  `minGeneralSubtreeSepArea`, `minArea`), `upperGridSet`, `shift`, `advance`, `advanceInf`,
  `lowerBoundSet`, and `softmax` (including `softmax_convex`).
- `Papers/arxiv_2506_09269/GridMotion.lean`: Discrete rigid motions of `ℤ²` preserving
  axis-aligned segments and subtree bounding boxes, plus `treeFits_mono`.
- `Papers/arxiv_2506_09269/Sym12.lean`: Symmetric 1-2 drawings (`Sym12Plan`), geometric gluing,
  `claim_recursion_formula`, and counterexample showing that the literal statement at
  `main.tex:242-246` requires subtree separation and an empty top ray.
- `Papers/arxiv_2506_09269/Sym12Reduction.lean`: Repaired Covella–Frati–Patrignani [2021, Lemma 3]
  (`exists_sym12_of_subtreeSep_emptyTopRay`), its corollary for arbitrary subtree-separated
  drawings (`exists_sym12_pred_area_le_of_subtreeSep`), `lemma_N_advance_S`, `upperGridSet_one`,
  and `upperGridSet_two`.
- `Papers/arxiv_2506_09269/ParetoDP.lean`: Computable polynomial-time dynamic programming algorithm
  (`computeParetoPairsTimed`, `computeParetoSteps_le`, `computeParetoSteps_isBigO`,
  `mem_computeParetoPairs_iff`) for Covella et al. [2021, Lemma 5], plus exact Pareto frontiers at
  levels `l = 1, 2, 3`.
- `Papers/arxiv_2506_09269/LowerBound.lean`: Section 4 lower-bound machinery
  (`lemma_advance_lower_bound`, `advance_shift_backward`, `f0`/`f1`/`f2` global minima,
  `lemma_lower_bound`), the `Ω(n^{1.031})` lower bounds (`lower_bound_treeFits_area`,
  `lower_bound_area_isBigO`, `lower_bound_general_subtreeSep_isBigO`), `SatisfiesExactConstants`,
  `iterOp`, `LimitingCurveConjecture`, and `not_literal_limiting_curve_asymptotic`.
- `Papers/arxiv_2506_09269/UpperBound.lean`: Section 3 and Section 5 upper-bound lemmas
  (`lemma_advance_upper_bound`, `upperGridSet_le_shift_of_invariant`,
  `upper_bound_subtreeSepArea_of_shift`, `upper_bound_area_of_shift`, `demo_delta_lt`,
  `section5_shift_advanceInf_to_advance`, `upper_bound_area_of_advanceInf`) and the sound
  fixed-point log-space convex half-space polygon certificate verifier (`LogPolyCert`,
  `checkLogPolyCert`, `checkLogPolyCert_sound`).
- `Papers/arxiv_2506_09269/UpperCert.lean`: Kernel-checked 94-knot certificate (`upperCert`,
  `upperCert_valid`), the headline `$O(n^{1.032})$` upper bound (`upper_bound_area_1032`), the
  `$O(n^{1.051})$` bound (`upper_bound_area_1051`), combined area bounds (`main_area_bounds`), and
  concrete non-degenerate `T_3` witnesses (`witness_ternary_level3`).

## Source-to-Lean Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2506_09269.*`) |
| --- | --- |
| Headline Upper Bound ($O(n^{1.032})$, `main.tex:1-6, 46-54, 593-671`) | `upper_bound_area_1032`, `main_area_bounds` |
| Preliminary Upper Bound ($O(n^{1.051})$, `main.tex:346-351`) | `demo_delta_lt`, `upper_bound_area_1051` |
| Definition of $T_l$ (`main.tex:131-135`) | `TernaryNode`, `completeTernaryTree`, `numNodes`, `card_ternaryNode` |
| Definition of subtree separation (`main.tex:141-147`) | `StraightLineOrthogonalDrawing`, `InSubtreeBBox`, `HasSubtreeSeparation` |
| Definition of $T_l \le (w, h)$ (`main.tex:162-170`) | `HasEmptyTopRay`, `RootOnMiddleLine`, `TreeFits`, `treeFits_mono` |
| Definition of symmetric 1-2 drawings (`main.tex:188-205`) | `Sym12Plan`, `Sym12Plan.toDrawing`, `IsVerticallySymmetric` |
| Lemma `claim_recursion_formula` (`main.tex:219-225`) | `claim_recursion_formula` |
| Lemma (Covella et al. Lemma 5, DP in poly-time, `main.tex:230-238`) | `IsParetoOptimal`, `computeParetoPairs`, `mem_computeParetoPairs_iff`, `computeParetoSteps_isBigO` |
| Lemma (Covella et al. Lemma 3, `main.tex:242-246`) | `exists_sym12_of_subtreeSep_emptyTopRay`, `exists_sym12_of_treeFits`, `exists_subtreeSep_drawing_not_dominated_by_sym12` |
| Exact small-level Pareto sets $l = 1, 2, 3$ (`main.tex:251-257`) | `isParetoOptimal_one_iff`, `isParetoOptimal_two_iff`, `isParetoOptimal_three_iff`, `witness_ternary_level3` |
| Definition of $\le$ on $\mathbb{R}^2$ (`main.tex:279-283`) | `Prod.le_def` (`Mathlib`) |
| Definition of upper-closure $C(A)$ (`main.tex:284-288`) | `upperClosure` (`Mathlib.Order.UpperLower.Closure`) |
| Definition of $E_l$ and $S_l = C(E_l)$ (`main.tex:289-293`) | `gridSizeSet`, `upperGridSet`, `upperGridSet_one`, `upperGridSet_two` |
| Definition of shift $\Delta(A, \delta)$ (`main.tex:299-302`) | `scaleOrderIso`, `shift`, `shift_zero`, `shift_shift` |
| Definition of advance $N(A)$ (`main.tex:304-316`) | `c1Map`, `c2Map`, `advance`, `mem_advance_iff` |
| Lemma `lemma_N_advance_S`: $N(S_l) = S_{l+1}$ (`main.tex:319-322`) | `lemma_N_advance_S` |
| Definition of $A \le B$ on upper-closed sets (`main.tex:324-326`) | `UpperSet` order (`A ≤ B ↔ (B : Set _) ⊆ A`) |
| Lemma `lemma_advance_upper_bound` (`main.tex:354-357`) | `lemma_advance_upper_bound`, `upperGridSet_le_shift_of_invariant` |
| Lemma (Section 3 asymptotic area bound, `main.tex:383-388`) | `upper_bound_subtreeSepArea_of_shift`, `upper_bound_area_of_shift` |
| Backward shift inequality (`main.tex:412-414`) | `advance_shift_backward` |
| Definition `def_advance_at_inf` of $N^\infty(A)$ (`main.tex:419-432`) | `c1InfMap`, `c2InfMap`, `advanceInf`, `advanceInf_shift` |
| Lemma `lemma_advance_lower_bound`: $N(S) \ge N^\infty(S)$ (`main.tex:440-444`) | `lemma_advance_lower_bound`, `advance_ge_of_advanceInf_ge` |
| Definition of $S(\sigma, \varepsilon)$ (`main.tex:461-466`) | `lowerBoundSet`, `mem_lowerBoundSet_iff`, `exp_eps_le_mul_of_mem_lowerBoundSet` |
| Lemma `lemma_lower_bound` (`main.tex:468-472`) | `softmax`, `f0`, `f1`, `f2`, `f0MinVal_le_f0`, `f1MinVal_le_max_f1_f2`, `lemma_lower_bound` |
| Theorem (Section 4 $\Omega(n^{1.031})$ lower bound, `main.tex:475-479`) | `lower_bound_treeFits_exp`, `lower_bound_treeFits_area`, `lower_bound_area_isBigO`, `lower_bound_general_subtreeSep_isBigO` |
| Exact constants equation (`main.tex:583-590`) | `SatisfiesExactConstants`, `exists_exact_constants` |
| Lemma (Section 5 passing from $N^\infty$ to $N$, `main.tex:604-609`) | `section5_shift_advanceInf_to_advance`, `upper_bound_area_of_advanceInf` |
| Conjecture (Section 5 limiting curve $P^\infty(S)$, `main.tex:681-687`) | `iterOp`, `iterOp_iterate_mono`, `limitingSet`, `LimitingCurveConjecture`, `not_literal_limiting_curve_asymptotic` |

## Formalization Notes

1. **Hypotheses in Covella–Frati–Patrignani [2021, Lemma 3] (`main.tex:242-246`, `arXiv:2506.09269`)**:
   As restated verbatim at `main.tex:242-246`, the lemma says that any straight-line orthogonal
   drawing $\Gamma$ of $T_l$ is dominated in both width and height by a symmetric 1-2 drawing,
   without explicitly repeating the subtree-separation and empty-top-ray conditions from the
   definition of $T_l \le (w, h)$ (`main.tex:162-170`). Without the empty-top-ray condition, even
   a subtree-separated drawing need not be dominated in width by any symmetric 1-2 drawing:
   `Papers.arxiv_2506_09269.exists_subtreeSep_drawing_not_dominated_by_sym12` constructs an
   explicit subtree-separated straight-line orthogonal drawing of $T_2$ in a $2 \times 3$ grid,
   whereas every symmetric 1-2 drawing of $T_2$ has width $3$ and height $2$. Including the
   intended subtree-separation and empty-top-ray hypotheses (even without requiring the root to lie
   on the middle vertical line) yields the sharp theorem
   `Papers.arxiv_2506_09269.exists_sym12_of_subtreeSep_emptyTopRay` (and hence
   `Papers.arxiv_2506_09269.exists_sym12_of_treeFits`), from which `lemma_N_advance_S` and all
   downstream theorems follow. Moreover, for arbitrary subtree-separated drawings of $T_{l+1}$
   without any empty-top-ray or middle-line assumption, rotating the unused root direction upward
   produces an empty-top-ray subtree-separated drawing of $T_l$ inside the same bounding box
   (`Papers.arxiv_2506_09269.exists_sym12_pred_area_le_of_subtreeSep`), establishing the
   identical $\Omega(n^{1.031})$ lower bound for all subtree-separated drawings
   (`Papers.arxiv_2506_09269.lower_bound_general_subtreeSep_isBigO`), matching the paper's
   Abstract.

2. **Logarithm in the Section 5 Limiting-Curve Conjecture (`main.tex:681-687`, `arXiv:2506.09269`)**:
   At `main.tex:683-684`, the asymptotic condition on the analytic boundary curve $f$ of
   $P^\infty(S) = \{(w, h) \mid h \ge f(w)\}$ is written as
   $f(\exp \omega) - (\varepsilon - \omega \cdot \sigma) \to 0$ as $\omega \to -\infty$ and
   $f(\exp \omega) - (\varepsilon - \omega / \sigma) \to 0$ as $\omega \to +\infty$, omitting
   $\log$ on $f(\exp \omega)$. Since $P^\infty(S) \subseteq S(\sigma, \varepsilon) \subseteq (0, \infty)^2$
   forces $f(\exp \omega) > 0$ while $\varepsilon - \omega / \sigma \to -\infty$ as
   $\omega \to +\infty$, no positive function satisfies the literal limit as printed
   (`Papers.arxiv_2506_09269.not_literal_limiting_curve_asymptotic`, with standing-hypothesis
   non-vacuity proved in `Papers.arxiv_2506_09269.exists_exact_constants`). In logarithmic coordinates
   matching `lowerBoundSet` (`main.tex:461-466`), the intended statement is
   $\log(f(\exp \omega)) - (\varepsilon - \omega \cdot \sigma) \to 0$ as $\omega \to -\infty$ and
   $\log(f(\exp \omega)) - (\varepsilon - \omega / \sigma) \to 0$ as $\omega \to +\infty$, which
   is formalized in `Papers.arxiv_2506_09269.LimitingCurveConjecture`.

3. **Unconditional Kernel Verification of the $O(n^{1.032})$ Upper Bound (`main.tex:593-671`)**:
   Section 5 of the paper obtains the $O(n^{1.032})$ upper bound numerically using a finite
   approximation to the shifted limiting curve $\Delta(P^\infty(S), d) \cap C(\{(w, h)\})$. To
   formalize this unconditionally inside Lean's kernel without external floating-point trust,
   `UpperBound.lean` defines a log-space convex half-space polygon $L \subseteq \mathbb{R}^2$ from
   integer-scaled knots and proves that convexity of `softmax` reduces
   $N^\infty(T) \le \Delta(T, \delta)$ to finitely many endpoint inequalities verified via
   fixed-point integer Taylor lower bounds (`natExpLb`). `UpperCert.lean` supplies a 94-knot,
   93-segment certificate (`upperCert`) with $\delta = 56684/100000$, verified by pure kernel
   `decide` (`upperCert_valid`). Combining this with `section5_shift_advanceInf_to_advance`
   ($\varepsilon = 4/100000$) gives $2(\delta + \varepsilon)/\log 3 < 1.032$ and proves
   `upper_bound_area_1032` and `upper_bound_area_1051` unconditionally under standard Lean axioms.
