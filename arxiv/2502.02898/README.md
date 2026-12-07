# Formalization of `arXiv:2502.02898v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Results on Logarithmic Coefficients for the Class of Bounded Turning
Functions** by Sanju Mandal and Molla Basir Ahamed (`arXiv:2502.02898v1`, submitted 2025-02-05).

## Scope

All compiled definitions, intermediate coefficient formulas, sharpness witnesses, and main
theorems (Theorems 3.1, 3.2, 4.1, 4.2, 5.1, 6.1, and 6.2) of `Man-Aha-GFTP12-05-02-2025.tex` are
formalized faithfully on canonical shared carriers (`Complex.IsSchlicht`,
`Complex.IsNormalizedAnalytic`, `Complex.IsSubordinate`, `Complex.IsNormalizedCaratheodory`,
`Complex.logCoeff`, `Complex.invLogCoeff`, `Complex.logHankelDet`, `Complex.invLogHankelDet`,
`Complex.taylorCoeffZero`, `Complex.ohnoSugawaY`).

## Source & Attribution

- **Title**: *Results on Logarithmic Coefficients for the Class of Bounded Turning Functions*
- **Author(s)**: Sanju Mandal, Molla Basir Ahamed
- **Copyright**: Copyright © 2025 Sanju Mandal, Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02898 (`arXiv:2502.02898v1`); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2502_02898.lean`](Papers/arxiv_2502_02898/): Root umbrella importing all five
  paper modules.
- [`Defs.lean`](Papers/arxiv_2502_02898/Defs.lean): Bean-shaped domain map `beanMap`, bounded turning class
  `IsBeanBoundedTurning`, primitive and extremal functions (`beanFromCaratheodory`,
  `beanExtremal`), exact Carathéodory coefficient bridge up to $a_5$, and unimodular rotation
  invariance.
- [`LogarithmicFormulas.lean`](Papers/arxiv_2502_02898/LogarithmicFormulas.lean): Identities `(2.2)`, `(3.2)`, `(3.4)` for
  logarithmic and inverse logarithmic coefficients, second Hankel determinants `logHankelTwoOne`
  (`Complex.logHankelDet f 2 1`) and `invLogHankelTwoOne` (`Complex.invLogHankelDet f 2 1`), and
  fourth-order Carathéodory–Schur parameterization.
- [`LogarithmicCoeffs.lean`](Papers/arxiv_2502_02898/LogarithmicCoeffs.lean): Theorem 3.1 (sharp bounds on
  $|\gamma_1|, |\gamma_2|, |\gamma_3|, |\gamma_4|$), formal counterexample for the fourth-order
  expansion in `(2.14)`/`(2.16)`/Section 3, and Theorem 5.1 (sharp generalized Zalcman bound
  $|a_2 a_3 - a_4| \le 1/8$).
- [`HankelDeterminants.lean`](Papers/arxiv_2502_02898/HankelDeterminants.lean): Theorem 3.2 (sharp bound
  $|H_{2,1}(F_f/2)| \le 1/144$), Theorem 4.1 (sharp bounds on $|\Gamma_1|, |\Gamma_2|$), and
  Theorem 4.2 (sharp bound $|H_{2,1}(F_{f^{-1}}/2)| \le 1/144$).
- [`ModuliDifferences.lean`](Papers/arxiv_2502_02898/ModuliDifferences.lean): Theorem 6.1 (sharp bounds
  $-1/(2\sqrt{23}) \le |\gamma_2| - |\gamma_1| \le 1/12$) and Theorem 6.2 (sharp bounds
  $-1/(2\sqrt{29}) \le |\Gamma_2| - |\Gamma_1| \le 1/12$).
- Reusable library prerequisites added in
  [`PaperLib/Analysis/UnivalentFunctions/CaratheodoryInequalities.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/CaratheodoryInequalities.lean):
  Ali (2003) Lemma 1 and Sim–Thomas (2020) Lemma 2 with sharpness witnesses.

## Theorem Correspondence

| Paper Item | Source Location | Lean Declaration | Notes |
| --- | --- | --- | --- |
| Def. 1.1 (Subordination) | L109–111 | `Complex.IsSubordinate` | Upstream canonical carrier |
| Def. 1.2 ($\mathcal{BT}_{\mathfrak{B}}$) | L130–135 | `Papers.arxiv_2502_02898.IsBeanBoundedTurning` | Exact `IsSchlicht f ∧ IsSubordinate (deriv f) beanMap` |
| Lemma A (Libera–Złotkiewicz) | L211–236 | `Complex.IsNormalizedCaratheodory.exists_coeff_one_two_three_repr` | Upstream `CaratheodorySchur` |
| Lemma B(i) (Choi–Kim–Sugawa) | L246–256 | `Complex.ohnoSugawaY_eq_of_mul_nonneg` | Upstream `OhnoSugawa` |
| Lemma C (Ma–Minda) | L271–287 | `Complex.IsNormalizedCaratheodory.norm_feketeSzego_le` | Upstream `Subordination` |
| Lemma D (Ali) | L289–294 | `Complex.IsNormalizedCaratheodory.norm_third_coeff_sub_le` | Sharpness in `norm_third_coeff_sub_caratheodoryExtremalOne_zero` |
| Theorem 3.1 ($|\gamma_1|, \dots, |\gamma_4|$) | L309–445 | `Papers.arxiv_2502_02898.theorem_3_1`, `theorem_3_1_sharp` | Sharp at `beanExtremal 1..4`; $|\gamma_4|$ proof repaired (see Formalization Notes) |
| Theorem 3.2 ($H_{2,1}(F_f/2)$) | L448–537 (`Th-2.1`) | `Papers.arxiv_2502_02898.norm_logHankelTwoOne_le`, `norm_logHankelTwoOne_beanExtremal_two` | Sharp bound `1/144` at `beanExtremal 2` on `Complex.logHankelDet f 2 1` |
| Theorem 4.1 ($|\Gamma_1|, |\Gamma_2|$) | L575–598 | `Papers.arxiv_2502_02898.theorem_4_1`, `theorem_4_1_sharp` | Sharp at `beanExtremal 1, 2` |
| Theorem 4.2 ($H_{2,1}(F_{f^{-1}}/2)$) | L600–689 | `Papers.arxiv_2502_02898.norm_invLogHankelTwoOne_le`, `norm_invLogHankelTwoOne_beanExtremal_two` | Sharp bound `1/144` at `beanExtremal 2` on `Complex.invLogHankelDet f 2 1` |
| Theorem 5.1 ($J_{2,3}$) | L691–712 (`Eq-4.1`) | `Papers.arxiv_2502_02898.norm_zalcman_two_three_le`, `norm_zalcman_two_three_beanExtremal_three` | Sharp bound `1/8` at `beanExtremal 3` |
| Lemma F (Sim–Thomas) | L724–748 | `Complex.IsNormalizedCaratheodory.norm_quad_sub_norm_linear_le`, `norm_linear_sub_norm_quad_le` | Sharpness in `CaratheodoryInequalities` |
| Theorem 6.1 ($|\gamma_2| - |\gamma_1|$) | L750–794 (`Th-7.1`) | `Papers.arxiv_2502_02898.logCoeff_moduli_diff_bounds`, `logCoeff_moduli_diff_upper_sharp`, `logCoeff_moduli_diff_lower_sharp` | Sharp bounds `-1/(2√23)` and `1/12` |
| Theorem 6.2 ($|\Gamma_2| - |\Gamma_1|$) | L797–841 (`Th-7.2`) | `Papers.arxiv_2502_02898.invLogCoeff_moduli_diff_bounds`, `invLogCoeff_moduli_diff_upper_sharp`, `invLogCoeff_moduli_diff_lower_sharp` | Sharp bounds `-1/(2√29)` and `1/12` |

## Formalization Notes

1. **Fourth-order Taylor expansion of $\sqrt{1 + \tanh(\omega(z))}$, $a_5$, and $\gamma_4$**
   (`Man-Aha-GFTP12-05-02-2025.tex`, lines 383, 395, 430–439, 470, 622, `arXiv:2502.02898v1`):
   For $p(z) = 1 + \sum_{n=1}^{\infty} c_n z^n \in \mathcal{P}$ and
   $\omega(z) = (p(z) - 1) / (p(z) + 1)$, equations `(2.14)` (line 383), `(2.23)` (line 470), and
   `(3.10)` (line 622) list the $z^4$ coefficient of $\sqrt{1 + \tanh(\omega(z))}$ as
   $$\frac{1}{4} c_4 - \frac{1}{4} c_1 c_3 - \frac{5}{32} c_2^2 + \frac{7}{32} c_1^2 c_2 - \frac{223}{6144} c_1^4,$$
   and consequently `(2.16)` (line 395) gives
   $$a_5 = \frac{1}{20} c_4 - \frac{1}{20} c_1 c_3 - \frac{1}{32} c_2^2 + \frac{7}{160} c_1^2 c_2 - \frac{223}{30720} c_1^4,$$
   leading to the expression at line 430
   $$\gamma_4 = \frac{1}{1474560}\bigl(-8857 c_1^4 + 43616 c_1^2 c_2 - 25600 c_2^2 - 42624 c_1 c_3 + 36864 c_4\bigr).$$
   Expanding $\sqrt{1 + \tanh(\omega(z))} = \sqrt{2 / (1 + e^{-2\omega(z)})} = 1 + \frac{1}{2}\omega - \frac{1}{8}\omega^2 - \frac{5}{48}\omega^3 + \frac{17}{384}\omega^4 + \cdots$
   with $\omega(z) = \frac{1}{2} c_1 z + \frac{1}{2}(c_2 - \frac{1}{2} c_1^2) z^2 + \frac{1}{2}(c_3 - c_1 c_2 + \frac{1}{4} c_1^3) z^3 + \frac{1}{2}(c_4 - c_1 c_3 + \frac{3}{4} c_1^2 c_2 - \frac{1}{2} c_2^2 - \frac{1}{8} c_1^4) z^4 + \cdots$,
   the exact fourth-order coefficients are
   $$b_4 = \frac{1}{4} c_4 - \frac{5}{16} c_1 c_3 - \frac{5}{32} c_2^2 + \frac{31}{128} c_1^2 c_2 - \frac{199}{6144} c_1^4,$$
   $$a_5 = \frac{b_4}{5} = \frac{1}{20} c_4 - \frac{1}{16} c_1 c_3 - \frac{1}{32} c_2^2 + \frac{31}{640} c_1^2 c_2 - \frac{199}{30720} c_1^4,$$
   and
   $$\gamma_4 = \frac{1}{1474560}\bigl(-8281 c_1^4 + 47072 c_1^2 c_2 - 25600 c_2^2 - 51840 c_1 c_3 + 36864 c_4\bigr).$$
   The difference between the true and printed $b_4$ is $c_1(c_1^3 + 6 c_1 c_2 - 16 c_3)/256$, which
   vanishes on $p(z) = (1 + t z)/(1 - t z)$ but is nonzero in general.
   - **Formal counterexample**: Proved under standard Lean axioms in
     `Papers.arxiv_2502_02898.fourth_coeff_expansion_counterexample` (`LogarithmicCoeffs.lean`)
     on $p(z) = 1 + z/2 \in \mathcal{P}$ ($c_1 = 1/2$, $c_2 = c_3 = c_4 = 0$) and
     $f = \mathrm{beanFromCaratheodory}\ p \in \mathcal{BT}_{\mathfrak{B}}$, where $a_5$ and
     $\gamma_4$ differ from `(2.16)` and line 430 by $1/20480$ and $1/40960$, respectively.
   - **Impact and repair**: Writing
     $-40 \gamma_4 = \gamma c_1^4 + \lambda c_2^2 + 2\alpha c_1 c_3 - \frac{3}{2}\beta c_1^2 c_2 - c_4$
     with the corrected coefficients gives
     $(\gamma, \lambda, \alpha, \beta) = (\frac{8281}{36864}, \frac{25}{36}, \frac{45}{64}, \frac{1471}{1728})$,
     for which the Ravichandran–Verma (Lemma E) discriminant evaluates to
     $+\frac{16558210865}{495338913792} > 0$ (verified in
     `Papers.arxiv_2502_02898.lemmaE_hypothesis_fails_for_true_gamma4`), so Lemma E does not
     apply. Nevertheless, the claimed sharp bound $|\gamma_4| \le 1/20$ of Theorem 3.1 holds and
     is proved directly under standard Lean axioms in
     `Papers.arxiv_2502_02898.norm_logCoeff_four_le` using unimodular rotation, the fourth-order
     Carathéodory–Schur parameterization, and polynomial positivity certificates on $[0, 1]^3$.
