# Configurations in the Euclidean Plane Associated to a System of Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

* **Author**: Francesco Colangelo
* **Title**: *Configurations in the Euclidean plane associated to a system of equations*
* **Source**: [arXiv:2506.14773](https://arxiv.org/abs/2506.14773) (`arXiv:2506.14773v1`)
* **Copyright**: Copyright © 2025 Francesco Colangelo
* **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of warranties**: Provided without warranties (see CC BY 4.0, Section 5).
* **Adaptation notice**: Lean 4 formalization adapted and modified from the source preprint.
* **Non-endorsement**: Neither the author nor any licensor endorses this adaptation or its use.

## Mathematical Overview & Scope

In the Euclidean plane $\mathbf{E}^2$ (`EuclideanSpace ℝ (Fin 2)`), fix four pairwise distinct points $A, B, C, D$ together with four non-zero real numbers $k_A, k_B, k_C, k_D$. System (*) consists of the four equations
$$\frac{1}{\|X - T\|^2} + \frac{1}{\|Y - T\|^2} = k_T, \qquad T \in \{A, B, C, D\},$$
for unknowns $X, Y \in \mathbf{E}^2$ (or $X, Y \in \mathbb{C}^2$).

All formalizations in this package and its supporting `PaperLib` module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

* **Main Theorem 1.1 & Theorem 5.7 (Finiteness of real and complex solutions)**: Under the two geometric conditions that no three of $A, B, C, D$ are collinear (`NoThreeCollinear P`) and no three of the four circles of center $T$ and radius $1/\sqrt{k_T}$ share a real point (`NoThreeCirclesCommonPoint P k`, equivalently in `Metric.sphere` terms via `noThreeCirclesCommonPoint_iff_sphere`), together with the explicit non-degeneracy guard `∀ i, k i ≠ 0` (excluding Lean's totalized `1 / 0 = 0` convention), System (*) has finitely many complex solutions (`finite_complexSystemSolutions`) and finitely many real solutions (`finite_realSystemSolutions`). Joint satisfiability of all standing hypotheses together with a real solution is witnessed by `exists_valid_configuration_and_real_solution`.
* **Section 6 Examples & Sharpness**:
  * *First Example* (`ncard_firstExample_realSolutions`, `ncard_firstExample_nonRealSolutions`, `ncard_firstExample_allComplexSolutions`): for the square $A = (-1,-1)$, $B = (-1,1)$, $C = (1,-1)$, $D = (1,1)$ and $k_T = 11/10$, both conditions $(i)$ and $(ii)$ hold, and System (*) has exact solution counts $16$ real, $8$ non-real complex, and $24$ total complex solutions.
  * *Second Example* (`infinite_secondExample_solutions`): for the collinear configuration $A = (-1,0)$, $B = (1,0)$, $C = (-2,0)$, $D = (2,0)$ with $k_A = k_B = -2/3$ and $k_C = k_D = 2/3$, condition $(ii)$ holds while $(i)$ fails, and System (*) has infinitely many complex solutions.
  * *Circle-concurrency sharpness* (`infinite_unitSquareHalfK_solutions`): for the unit-square configuration with $k_T = 1/2$, condition $(i)$ holds while $(ii)$ fails, and System (*) has infinitely many complex solutions.
* **Subsection 5.2 Elimination & Unconditional Bézout Bound (`≤ 48`)**: After similarity normalization sending $A \mapsto (0,0)$ and $B \mapsto (1,0)$, elimination of $(y_1, y_2)$ yields a degree-$6$ polynomial $H(\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C)$ and a multilinear degree-$4$ polynomial $F(\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C, \bar{\Gamma}_D)$ with exact leading coefficients (`coeff_elimPolyH_top`, `coeff_elimPolyF_top`). Using the projective Macaulay U-resultant Bézout theorem (`MvPolynomial.ncard_affineCommonZeros_le_of_finite_at_infinity` in `PaperLib/RingTheory/MvPolynomial/ProjectiveBezout.lean`), `elimPolyHTopCoeff ≠ 0` under Condition `(ii)` (`elimPolyHTopCoeff_ne_zero_of_noThreeCirclesCommonPoint`), and finiteness of `gammaBarAlgebraicSet` (`finite_gammaBarAlgebraicSet`), the cardinality of `gammaBarAlgebraicSet`, the complex solution set, and the real solution set of System (*) are unconditionally bounded by `48` (`ncard_gammaBarAlgebraicSet_le_48`, `ncard_complexSystemSolutions_le_48`, `ncard_realSystemSolutions_le_48`).

## Formalization Notes

The following minor mathematical discrepancies and typographical slips occur in the compiled TeX source `main.tex` (`arXiv:2506.14773v1`), and are handled via explicit counterexamples and exact repairs:

1. **Condition `(i)` phrasing (`main.tex:65`, Abstract; `main.tex:111`, Theorem 1.1)**: Condition `(i)` prints *"no three of the fixed points $A,B,C,D$ are coplanar"* (carried over from the 3D setting), whereas every subset of $\mathbf{E}^2$ is coplanar (`coplanar_subset_euclideanPlane`). Throughout the proofs and examples (`main.tex:183, 319, 326, 597`), the intended hypothesis is planar non-collinearity (`NoThreeCollinear`).
2. **Condition `(ii)` phrasing and non-positive $k_T$ (`main.tex:66–67, 112–113`)**: The compiled statement prints *"radius $1/\sqrt{k_T}$ with share a common point"* (omitting $T \in \{A, B, C, D\}$). For $0 < k_T$, `configCircle T kT` equals `Metric.sphere T (1 / Real.sqrt kT)` (`configCircle_eq_sphere_of_pos`); for $k_T \le 0$ (as in the Second Example), the real circle is empty (`configCircle_eq_empty_of_nonpos`). Both cases are unified in `NoThreeCirclesCommonPoint` and characterized via `noThreeCirclesCommonPoint_iff_sphere`.
3. **Minor algebraic display typos (`main.tex:181, 289–290, 442, 546`)**:
   * `main.tex:181` writes `$(A - T) \cdot X = 2(a_1 - t_1)x_1 + 2(a_2 - t_2)x_2 + 2(a_3 - t_3)x_3$`, doubling the factor `2` and retaining a third coordinate; the intended planar equations (`main.tex:195–196, 232–234`) are proved in `two_mul_sub_dot_eq_gammaVal_sub`.
   * Eq. (14) (`main.tex:289–290`, the projective homogenization display) omits exponents on `Z` in constant terms; the genuine degree-$4$ homogenization is `homSystemPoly`, whose infinity locus at `Z = 0` matches `main.tex:293` (`homSystemPolyInfinity_eq_zero_iff`).
   * Eq. (18) (`main.tex:442`, the normalized $\bar{\Gamma}_T$ system) prints `-2 y_2 d_1` in place of `-2 y_2 d_2` on the right-hand side of the fourth equation; `normalized_gammaBar_eqs` proves the exact identity.
   * `main.tex:546` prints `$F(\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C) = 0$` omitting the fourth argument $\bar{\Gamma}_D$.
4. **Non-vanishing of $\Gamma_T(Y)$ along curve branches (Subsection 5.1, Lemma 5.3, `main.tex:311`)**: Lemma 5.3 states that $\Gamma_T(Y)$ does not vanish at any branch of an irreducible curve component $\mathcal{C}$, arguing that $\Gamma_T(\gamma) = 0$ yields $\|Y - T\|^2 = 0$ and omits the $-\|T\|^2$ term of Eq. (4) (the defining equation for $\Gamma_T(Y)$). When $T = 0$ and $f \nmid \|Y\|^2$ the claim holds (`curveGamma_ne_zero_of_zero`). In general, vanishing of $\Gamma_T(Y)$ is characterized by $(1 - k_T \|T\|^2)\|Y - T\|^2 + \|T\|^2 = 0$ (`curveGamma_eq_zero_iff`, `ord_curveGamma_pos_iff_of_isPlaceCenteredAtAffine`). Two explicit counterexamples are formalized:
   * On the First Example (`A = (-1,-1)`, `k_A = 11/10`), `curveDistSq_and_curveGamma_firstExampleCounterCircle` exhibits the irreducible circle `(Y_0 + 1)^2 + (Y_1 + 1)^2 - 5/3 = 0` along which `curveDistSq ≠ 0` and `curveGamma` vanishes identically.
   * On the Second Example (`secondExample_curveGamma_zero_witness`), along the genuine curve component `Y_0 = 0` of `systemVariety`, at the solution point `η = (0, i √(8/5))` (paired with `X = (0, 0)`), there is an affine branch `γ` centered at `η` with `0 < γ.ord (curveGamma f (secondExamplePoints 0) (secondExampleK 0))`.
   * Theorem 5.7 (`finite_complexSystemSolutions`) and Lemmas 5.4–5.6 remain completely valid because their proofs depend only on non-vanishing of the denominator `k_T \|Y - T\|^2 - 1` (Lemma 5.2, `curveGammaDenom_ne_zero`).
5. **Leading coefficient of $H(\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C)$ (Subsection 5.2, `main.tex:509`)**: The compiled display gives `(c_1^2 + c_2^2 - 2 c_1 + 1)((c_1^2 + c_2^2) k_A - 2 c_1 k_A + 1) \bar{\Gamma}_A^2 \bar{\Gamma}_B^2 \bar{\Gamma}_C^2`, whereas exact elimination yields `elimPolyHTopCoeff c_1 c_2 k_A k_B k_C` (`coeff_elimPolyH_top`). On the similarity-normalized First Example (`c_1 = c_2 = 1`, `k = 22/5`), `elimPolyHTopCoeff = 123687168 / 15625` while the compiled formula evaluates to `1` (`elimPolyHTopCoeff_ne_compiled_display`). Crucially, `elimPolyHTopCoeff` is proved non-zero under `NoThreeCirclesCommonPoint` (`elimPolyHTopCoeff_ne_zero_of_noThreeCirclesCommonPoint`), preserving the `≤ 48` Bézout bound.
6. **Leading coefficient of $F(\bar{\Gamma}_A, \bar{\Gamma}_B, \bar{\Gamma}_C, \bar{\Gamma}_D)$ (Subsection 5.2, Eq. (23), `main.tex:543`)**: The compiled display omits three cubic-$k$ terms `k_A k_C k_D (c_1 d_2 - c_2 d_1) + k_A k_B k_C c_2 - k_A k_B k_D d_2` compared to the exact coefficient `elimPolyFTopCoeff` (`coeff_elimPolyF_top`). On the normalized First Example (`c_1 = c_2 = 1`, `d_1 = 0`, `d_2 = 1`, `k = 22/5`), `elimPolyFTopCoeff = 0` while the compiled display gives `-10648 / 125` (`elimPolyFTopCoeff_ne_compiled_display`). The `≤ 48` Bézout bound remains unaffected because the infinity bound uses only the degree-$6$ component of `elimPolyH` and the degree-$2$ component of `elimQuadC`.

## Module Map

| Module | Paper Section (`arXiv:2506.14773v1`) | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib/RingTheory/MvPolynomial/ProjectiveBezout.lean` | General algebraic geometry prerequisite | `MvPolynomial.card_projectiveCommonZeros_le`, `MvPolynomial.ncard_affineCommonZeros_le_of_finite_at_infinity` |
| `Papers/arxiv-2506.14773.lean` | Root export module | Re-exports all nine modules |
| `Papers/arxiv-2506.14773/Configuration.lean` | Sections 1 & 3 | `IsRealSystemSolution`, `IsComplexSystemSolution`, `NoThreeCollinear`, `NoThreeCirclesCommonPoint`, `gammaVal` |
| `Papers/arxiv-2506.14773/LinearRelations.lean` | Section 4 & Section 5 setup | `eq_of_isComplexSystemSolution` (Lemma 4.1), `det_gammaMatrix_eq_zero` (Lemma 4.2), `gammaQuadRel_eq_zero` (Lemma 4.3), `homSystemPoly` |
| `Papers/arxiv-2506.14773/PlaneCurveBranches.lean` | Section 2 | `PlaneCurveFunctionField`, `branchLaurentAlgHom`, `finite_poles_planeCurve`, `mem_range_algebraMap_iff_forall_ord_nonneg`, `exists_common_zero_segreMultilinear` |
| `Papers/arxiv-2506.14773/Examples.lean` | Section 6 | `ncard_firstExample_realSolutions`, `ncard_firstExample_nonRealSolutions`, `ncard_firstExample_allComplexSolutions`, `infinite_secondExample_solutions`, `infinite_unitSquareHalfK_solutions` |
| `Papers/arxiv-2506.14773/CurveFiniteness.lean` | Section 5 & Subsection 5.1 | `ringKrullDim_systemVariety_le_one` (Lemma 5.1), `curveGammaDenom_ne_zero` (Lemma 5.2), `curveGamma_eq_zero_iff` (Lemma 5.3 repair), `ord_curveGamma_nonneg_of_isAffinePlace` (Lemma 5.4), `ord_curveGamma_nonneg_of_isPlaceAtInfinity` (Lemma 5.5), `exists_algebraMap_eq_curveGamma` (Lemma 5.6), `finite_complexSystemSolutions` (Theorem 5.7), `finite_realSystemSolutions` (Theorem 1.1) |
| `Papers/arxiv-2506.14773/ZeroDimElimination.lean` | Subsection 5.2 (elimination) | `normalizeSimil`, `normalizeK`, `gammaBarVal`, `elimPolyH`, `elimPolyU`, `elimPolyV`, `elimPolyF`, `coeff_elimPolyH_top`, `coeff_elimPolyF_top` |
| `Papers/arxiv-2506.14773/ZeroDimBound.lean` | Subsection 5.2 (algebraic set & finiteness) | `gammaBarAlgebraicSet`, `elimPolyHTopCoeff_ne_compiled_display`, `elimPolyFTopCoeff_ne_compiled_display`, `finite_systemVariety`, `finite_gammaBarAlgebraicSet` |
| `Papers/arxiv-2506.14773/ZeroDimProjectiveBound.lean` | Subsection 5.2 (Bézout bound `≤ 48`) | `elimPolyHTopCoeff_ne_zero_of_noThreeCirclesCommonPoint`, `ncard_gammaBarAlgebraicSet_le_48`, `ncard_complexSystemSolutions_le_48`, `ncard_realSystemSolutions_le_48` |
| `Papers/arxiv-2506.14773/MainResults.lean` | Completeness & non-vacuity | `noThreeCirclesCommonPoint_iff_sphere`, `IsPlaceCenteredAtAffine.exists_powerSeries_rep`, `ringKrullDim_systemVariety_eq_zero_or_one`, `ord_curveGamma_pos_iff_of_isPlaceCenteredAtAffine`, `secondExample_curveGamma_zero_witness`, `exists_valid_configuration_and_real_solution` |
