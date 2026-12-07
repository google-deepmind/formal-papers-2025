# Formalization of *The Symmetry Coefficient of Positively Homogeneous Functions* (`arXiv:2504.18296v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Max Nilsson and Pontus Giselsson,
*The Symmetry Coefficient of Positively Homogeneous Functions* (`arXiv:2504.18296v1`).

All declarations live inside `namespace Papers.arxiv_2504_18296` and are proved solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom
pillars. Legendre potentials, Bregman divergences, Fenchel conjugates, symmetry coefficients,
quasiconcavity, and asymptotic equivalence are stated directly on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`VariationalAnalysis.InGamma0`, `VariationalAnalysis.IsLegendre`,
`VariationalAnalysis.IsRockafellarEssentiallySmooth`, `TauCeti.fenchelConjugate`,
`Optimization.erealBregmanDiv`, `Optimization.bregmanSymmetryCoeff`, `QuasiconcaveOn`,
`Asymptotics.IsEquivalent`, `EuclideanSpace ℝ (Fin n)`, and `Matrix.PosDef`).

Every compiled definition, lemma, proposition, theorem, corollary, algorithm specification, table
entry, remark, and example in the paper is formalized. A minor local discrepancy in
Proposition 4.1 (differentiability of $f_p$ at $u = 0$ fails when $1 < p < 2$) is documented
with formally proved counterexamples and adjusted formulations in `## Formalization Notes`;
all downstream results hold verbatim.

## Module Map

- `Papers/arxiv_2504_18296.lean` — Root export module re-exporting all submodules below.
- `Papers/arxiv_2504_18296/Defs.lean` — Positive homogeneity predicates (`IsPosHomOn`,
  `IsERealPosHomOn`), power and piecewise-quadratic potentials (`absPow`, `lpNormPow`,
  `l2NormPow`, `piecewiseQuad`), auxiliary functions (`fp`, `gp`, `gpNat`, `triangularNum`,
  `tetrahedralNum`, `h1Poly`, `h2Poly`), and the equivalence `inGamma0_and_isLegendre_iff`
  connecting `InGamma0 ∧ IsLegendre` with Rockafellar's Section 26 definition.
- `Papers/arxiv_2504_18296/Preliminaries.lean` — Section 2: unconditional conjugation invariance
  `bregmanSymmetryCoeff_fenchelConjugate`, Proposition 2.1 (`basic_proposition`,
  `basic_proposition_general`), Proposition 2.2 (`general_symmetry_lower_bound`),
  Proposition 2.3 (`symmetry_when_separable`), Bauschke–Bolte–Teboulle Proposition 2
  (`bregmanSymmetryCoeff_eq_zero_of_not_isOpen_effDom`), and Legendre / Fenchel-conjugate
  properties of `absPow`, `lpNormPow`, and `l2NormPow`.
- `Papers/arxiv_2504_18296/PosHomogeneous.lean` — Section 3: Lemma 3.1
  (`gradient_and_bregmanDiv_isPosHomOn`), Lemma 3.2 (`effDom_eq_univ_of_isLegendre_isPosHomOn`),
  Proposition 3.1 (`posHom_legendre_full_domain`), Proposition 3.2 (`posHom_legendre_cases`),
  Theorem 3.1 (`converse_euler_posHom`), Proposition 3.3 (`perfect_symmetry_iff_quadratic_general`,
  `perfect_symmetry_iff_posDef_quadratic`), Proposition 3.4 (`sum_posHom_symmetry_bounds`),
  Corollary 3.1 (`sum_two_posHom_symmetry`), and Remark 3.1 (`bregmanSymmetryCoeff_piecewiseQuad_eq`,
  `remark_necessity_of_strict_degrees`).
- `Papers/arxiv_2504_18296/Symmetry1D.lean` — Section 4 (Part 1): Proposition 4.1
  (`first_proposition_of_p_norms`, plus formalization note counterexamples `fp_not_differentiableAt_zero`,
  `fp_not_differentiableOn_Ioo` and adjusted formulations `fp_differentiableOn`,
  `fp_differentiableOn_of_two_le`), Corollary 4.1 (`tendsto_bregmanSymmetryCoeff_absPow_atTop`,
  `tendsto_bregmanSymmetryCoeff_absPow_nhdsGT_one`), Proposition 4.2 (`technical_lemma_part_one`,
  `technical_lemma_part_two`), Corollary 4.2 (`bregmanSymmetryCoeff_absPow_eq_inv_max`),
  Algorithm 1 correctness (`algorithm1_correctness`), and Corollary 4.3
  (`bregmanSymmetryCoeff_absPow_strictAnti_and_strictMono`).
- `Papers/arxiv_2504_18296/Asymptotics1D.lean` — Section 4 (Part 2): Theorem 4.1
  (`symmetry_sum_absPow`) and Theorem 4.2 (`bregmanSymmetryCoeff_absPow_gt_inv_two_mul`,
  `bregmanSymmetryCoeff_absPow_eventually_lt`, `tendsto_two_mul_bregmanSymmetryCoeff_absPow`,
  `bregmanSymmetryCoeff_absPow_isEquivalent`, `asymptotic_theorem_1d`).
- `Papers/arxiv_2504_18296/SymmetryND.lean` — Section 5: Corollary 5.1
  (`bregmanSymmetryCoeff_lpNormPow`), Theorem 5.1 (`bregmanSymmetryCoeff_l2NormPow`,
  `bregmanSymmetryCoeff_l2NormPow_of_neZero`), and Theorem 5.2 (`symmetry_sum_normPow`).
- `Papers/arxiv_2504_18296/AppendixPoly.lean` — Section 6 (Appendix A): triangular/tetrahedral
  recurrences, Proposition A.1 (`appendix_prop_one`), Proposition A.2 (`appendix_prop_two`),
  combined factorization (`gpNat_factorization`), palindromic reduction for $p = 8$
  (`h2Poly_eight_palindromic`), and algebraic root / closed-form evaluations for
  $p \in \{3, 4, 6, 8, 10\}$.
- `Papers/arxiv_2504_18296/ClosedFormValues.lean` — Table 1 & Section 6 exact values of
  $\alpha(|\cdot|^p)$ for $p \in \{2, 3, 4, 6, 8, 10\}$ (`bregmanSymmetryCoeff_absPow_two`,
  `_three`, `_four`, `_six`, `_eight`, `_ten`), and Section 3 Example 3.1
  (`example_three_piecewiseQuad_tendsto_zero`, `example_three_strictly_below_upper_bound`).
- `Papers/arxiv_2504_18296/MainCorollaries.lean` — Corollary 5.2 (`cor_asymptotic_higher_dim`)
  and the Introduction quartic-plus-quadratic corollary (`symmetry_omega_beta_gamma`, establishing
  $\alpha(\frac{\beta}{4}\|\cdot\|_2^4 + \frac{\gamma}{2}\|\cdot\|_2^2) = 2 - \sqrt{3}$).

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source of
Max Nilsson and Pontus Giselsson, *The Symmetry Coefficient of Positively Homogeneous Functions*
(`arXiv:2504.18296v1`, submitted 2025-04-25), together with formalized counterexamples and sharp
repairs.

### 1. Differentiability of `f_p` at `u = 0` for `1 < p < 2` (Proposition 4.1)

- **Location**: `sections/4_The_Symmetry_Coefficient_of_1d.tex`,
  line 18 (Proposition 4.1, `arXiv:2504.18296v1`).
- **Compiled statement**: For every `p > 1`, the function
  $$f_p(u) = \frac{|u|^p - p u + (p - 1)}{(p - 1)|u|^p - p \mathrm{sgn}(u)|u|^{p - 1} + 1} \quad (u \neq 1), \qquad f_p(1) = 1$$
  is asserted to be differentiable on the entire interval $(-1, 1)$.
- **Note**: When $1 < p < 2$, the term $-p \mathrm{sgn}(u)|u|^{p-1}$ in the
  denominator has an infinite vertical tangent at $u = 0$, causing the difference quotient
  $(f_p(u) - f_p(0))/u$ to diverge to $+\infty$ as $u \to 0^+$. Consequently, $f_p$ is not
  differentiable at $u = 0$ for any $p \in (1, 2)$.
- **Formalized counterexamples** (verified under standard Lean axioms in
  `Papers/arxiv_2504_18296/Symmetry1D.lean`):
  - `Papers.arxiv_2504_18296.fp_not_differentiableAt_zero`: for all $p \in (1, 2)$,
    `¬ DifferentiableAt ℝ (fp p) 0`.
  - `Papers.arxiv_2504_18296.fp_not_differentiableOn_Ioo`: for all $p \in (1, 2)$,
    `¬ DifferentiableOn ℝ (fp p) (Set.Ioo (-1) 1)`.
- **Adjusted formulations** (verified in `Papers/arxiv_2504_18296/Symmetry1D.lean`):
  - For all $p > 1$, $f_p$ is differentiable on $(-1, 1) \setminus \{0\}$
    (`Papers.arxiv_2504_18296.fp_differentiableOn`).
  - For all $p \ge 2$, $f_p$ is differentiable on the full interval $(-1, 1)$
    (`Papers.arxiv_2504_18296.fp_differentiableOn_of_two_le`).
- **Downstream impact**: None. Every subsequent result invoking differentiability of $f_p$
  (Proposition 4.2, Corollary 4.2, Algorithm 1, and all downstream theorems) assumes $p > 2$,
  where $f_p$ is indeed differentiable on $(-1, 1)$.

## Source & Attribution

- **Title**: *The Symmetry Coefficient of Positively Homogeneous Functions*
- **Author(s)**: Max Nilsson, Pontus Giselsson
- **Copyright**: Copyright © 2025 Max Nilsson, Pontus Giselsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18296 (`arXiv:2504.18296v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
