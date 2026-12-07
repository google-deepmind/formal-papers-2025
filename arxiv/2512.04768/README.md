# Bohr-Rogosinski Inequalities for bounded analytic functions (`arXiv:2512.04768`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`, dated `2025-12-04`). Every compiled result in the preprint has been formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with the missing domain hypotheses restored and exact optimal weights established; each discrepancy below is paired with a formal counterexample or strictness witness in `namespace Papers.arxiv_2512_04768`.

### 1. Missing radius restriction in the pseudo-area bound (Eq. (1.5))

- **Source location**: `Paper-10-Ahamed-Roy-04-12-2025.tex:402-404` (Eq. (1.5)).
- **Note**: Eq. (1.5) states
  $$\frac{S_r}{\pi - S_r} \le \frac{r^2(1 - |a_0|^2)^2}{(1 - r^2)(1 - r^2|a_0|^4)}$$
  for $f \in \mathcal{B}$ without displaying the radius bound $0 \le r \le 1/\sqrt{2}$ inherited from the underlying area inequality Eq. (2.1) (`Paper-10-Ahamed-Roy-04-12-2025.tex:434`). When $r > 1/\sqrt{2}$, the inequality fails even while $S_r(f) < \pi$.
- **Counterexample (`Papers.arxiv_2512_04768.counterexample_pseudoAreaRatio_gt_inv_sqrt_two` in [`AreaBounds.lean`](Papers/arxiv_2512_04768/AreaBounds.lean))**: For $f(z) = z^2 \in \mathcal{B}$ and $r = 4/5 \in (1/\sqrt{2}, 1)$, $S_{4/5}(f) = \frac{512}{625}\pi < \pi$ and $a_0 = f(0) = 0$, so
  $$\frac{S_{4/5}(f)}{\pi - S_{4/5}(f)} = \frac{512}{113} > \frac{16}{9} = \frac{r^2(1 - |a_0|^2)^2}{(1 - r^2)(1 - r^2|a_0|^4)}.$$
- **Resolution**: Formalized with the sharp domain restriction $0 \le r \le 1/\sqrt{2}$ in `IsDiskSchur.pseudoAreaRatio_le`.

### 2. Four-decimal rounding in Theorem F(ii)

- **Source location**: `Paper-10-Ahamed-Roy-04-12-2025.tex:384-386` (Theorem F, part (ii)).
- **Note**: The exact critical weight $\lambda_2 = \frac{-81 + 1044 a + 54 a^2 - 116 a^3 - 5 a^4}{162(a + 1)^2(2 a - 1)}$ at the unique root $a \in (0, 1)$ of $-513 + 910 t + 80 t^2 + 2 t^3 + t^4 = 0$ satisfies $16.4617 < \lambda_2 < 16.4618$ (`ismagilovLambdaTwo_bounds`; numerically $\approx 16.461781$). The printed rounded constant `16.4618..` lies strictly above $\lambda_2$, causing the inequality to exceed $1$ at the extremal function `Complex.diskMoebiusSub ismagilovRootTwo`.
- **Counterexample (`Papers.arxiv_2512_04768.theoremF_two_printed_erratum` in [`AreaBohrBounds.lean`](Papers/arxiv_2512_04768/AreaBohrBounds.lean), [`AlgebraicOptimaF.lean`](Papers/arxiv_2512_04768/AlgebraicOptimaF.lean))**: Substituting `16.4618` at $f = f_{a}$ ($a = \text{ismagilovRootTwo}$) and $z = -1/3$, $r = 1/3$ yields a value strictly greater than $1$.
- **Resolution**: Formalized with the exact symbolic weight `ismagilovLambdaTwo` in `theoremF_two`, with exact attainment `theoremF_two_eq_on_diskMoebiusSub` and sharpness `theoremF_two_sharp_lambda`.

### 3. Printed decimal weights in the Huang–Liu–Ponnusamy displays

- **Source location**: `Paper-10-Ahamed-Roy-04-12-2025.tex:394-400`.
- **Note**:
  1. In the first display ($0 \le r \le 1/3$, L395–396), the printed constant `14.796883...` lies strictly below the exact optimal weight $\lambda_1^H \in (14.796996, 14.796997)$ (`huangLambdaOne_bounds`), so the inequality is strict whenever $|f(0)| < 1$ and equality is never attained on $f_a(z) = (a - z)/(1 - a z)$ for $a \in [0, 1)$.
  2. In the second display ($0 \le r \le 1/(3 - |a_0|)$, L398–400), the printed constant `13.966088...` lies strictly above the exact optimal weight $\lambda_2^H \in (13.966086, 13.966087)$ (`huangLambdaTwo_bounds`), causing the bound to fail at the extremal root `huangRootTwo`.
- **Witnesses ([`AreaBohrBounds.lean`](Papers/arxiv_2512_04768/AreaBohrBounds.lean), [`AlgebraicOptimaHuang.lean`](Papers/arxiv_2512_04768/AlgebraicOptimaHuang.lean))**: `huang_one_printed_strict_of_norm_zero_lt_one` and `huang_one_printed_not_eq_on_diskMoebiusSub` establish strictness and non-attainment for `14.796883`; `huang_two_printed_erratum` establishes violation of $\le 1$ for `13.966088` on `Complex.diskMoebiusSub huangRootTwo` at $r = 1/(3 - a_2)$.
- **Resolution**: Both displays are proved sharply for the exact roots and weights `huangLambdaOne` and `huangLambdaTwo` in `huang_one` and `huang_two`, with equality attainment and sharpness proved.

### 4. Statement omissions, cubic typo, and rounding in Theorem 2.1

- **Source location**: `Paper-10-Ahamed-Roy-04-12-2025.tex:437-458` (Theorem 2.1) and proof `503-544`.
- **Discrepancies**:
  1. **Missing radius hypothesis**: The theorem statement (`L440`) omits the condition $|z| = r \le (\sqrt{17} - 3)/4$ (used in the proof at `L501` and requested by Problem 1.3). On every $r \in ((\sqrt{17} - 3)/4, 1)$, the inequality fails (`thm21_counterexample_unrestricted_radius` in [`MainResults.lean`](Papers/arxiv_2512_04768/MainResults.lean)).
  2. **Cubic coefficient typo in $A_2(a_*)$**: Line `450` (and again in $A_3'(a)$ at `L520`) prints `(79457 - 1927\sqrt{17})a^3` instead of `(79457 - 19271\sqrt{17})a^3` (dropping the trailing digit `1` in `19271`). With `1927\sqrt{17}`, the denominator $A_2(a_*)$ turns positive while $A_1(a_*) < 0$, producing a negative $\lambda < 0$ for which the operator stays strictly below $1$ whenever $|f(0)| < 1$ and never attains $1$ on $f_a$ (`printed_lambda_lt_zero`, `thm21_printed_polyA2_strict`).
  3. **Upward rounding `18.0215...`**: With the exact polynomial $A_2(a_*)$, the critical weight satisfies $18.0214 < \lambda < 18.0215$ (`bohrRogosinskiAreaLambda_bounds`; numerically $\approx 18.0214596$). Substituting `18.0215` makes the operator strictly exceed $1$ at $(f_{a_*}, -r_0, r_0)$ (`areaMajorant_rounded_18_0215_gt_one`, `thm21_rounded_18_0215_counterexample`).
  4. **Proof display typos**: Line `523` writes $A_3(a_*) = \frac{8 \Psi_1^*(a_*)}{A_2(a_{**})}$ instead of $-\frac{8 \Psi_1^*(a_*)}{A_2(a_*)}$; line `503` and `536` mix $|a_0|$ with $a$, and line `543` writes $\lambda_* > \lambda$ for $\lambda_1 > \lambda$.
- **Resolution**: Formalized with $r \le (\sqrt{17} - 3)/4$, corrected `polyA2`, and exact `bohrRogosinskiAreaLambda` in `thm21_bohrRogosinski_area`, with attainment `thm21_bohrRogosinski_area_eq` and sharpness `thm21_bohrRogosinski_area_sharp`.

### 5. Quadratic typo and proof display slips in Theorem 2.2 (Eq. (2.3))

- **Source location**: `Paper-10-Ahamed-Roy-04-12-2025.tex:459-480` (Theorem 2.2, Eq. (2.3)) and proof `553-578` (Eq. (2.6)).
- **Discrepancies**:
  1. **Quadratic coefficient typo in $\Psi_2^*(t)$**: Line `475` prints `-32(-129741581 + 314668555\sqrt{17})t^2` instead of `-32(-1297411581 + 314668555\sqrt{17})t^2` (missing one `1` digit in `1297411581`). The printed polynomial has its unique $(0, 1)$-root in $(0, 1/2000)$, yielding a weight $\mu_{\text{pr}} < 8$ for which the operator stays strictly below $1$ whenever $|f(0)| < 1$ (`existsUnique_root_psiTwoStarPrinted_Ioo`, `printed_mu_lt_eight`, `thm22_printed_psiTwoStar_strict`).
  2. **Proof display slips (`L553`, `L557`, `L575`)**: Line `553` omits $(5 - 3\sqrt{17})^2$ from the denominator on the right-hand side and prints $(8 + (-13 + 3\sqrt{17})a^2)^4$ instead of $(8 + (-13 + 3\sqrt{17})a^4)^2$ (verified cleanly in `pseudoAreaMajorant_at_sharpRadius`); line `557` (Eq. (2.6)) prints $Q_1$ for all terms $Q_0 + Q_1 a + Q_2 a^2 + \dots + Q_9 a^9$; and line `575` gives $E_3(0) = 4287.01$, whereas $E_3(\mu, 0) < 3052$ (`polyE3_at_zero_lt`; numerically $\approx 3051.64$).
- **Resolution**: Formalized with corrected `psiTwoStar` and exact `bohrRogosinskiPseudoAreaMu` ($\in (16.0824, 16.0825)$) in `thm22_bohrRogosinski_pseudoArea`, together with attainment `thm22_bohrRogosinski_pseudoArea_eq` and sharpness `thm22_bohrRogosinski_pseudoArea_sharp` and `thm22_bohrRogosinski_pseudoArea_radius_sharp`.

## Source & Attribution

- **Title**: *Bohr-Rogosinski Inequalities for bounded analytic functions*
- **Author(s)**: Molla Basir Ahamed, Partha Pratim Roy
- **Copyright**: Copyright © 2025 Molla Basir Ahamed, Partha Pratim Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04768 (`arXiv:2512.04768v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled definition, background theorem, intermediate lemma, and main theorem in Molla Basir Ahamed and Partha Pratim Roy, *"Bohr-Rogosinski Inequalities for bounded analytic functions"* (`arXiv:2512.04768v1`, dated `2025-12-04`, compiled from `Paper-10-Ahamed-Roy-04-12-2025.tex`). All declarations live strictly inside `namespace Papers.arxiv_2512_04768`, build directly on the canonical complex-analytic carriers of `Mathlib`, `TauCeti`, and `PaperLib` (`Complex.IsDiskSchur`, `Complex.IsBoundedHolomorphicOn`, `Complex.taylorCoeffZero`, `Complex.bohrMajorantSum`, `Complex.bohrRogosinskiSum`, `Complex.diskDirichletArea`, and `Complex.diskMoebiusSub`), and rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the source TeX omits a hypothesis already required by its own proof (`r <= 1 / sqrt 2` in Eq. (1.5), `r <= (sqrt 17 - 3) / 4` in Theorem 2.1) or prints a rounded weight or polynomial typo that breaks equality or upper boundedness (Theorem F(ii), the two Huang–Liu–Ponnusamy displays, Theorem 2.1, and Theorem 2.2), the formalization proves both the exact sharp statements and explicit Lean 4 counterexample/strictness witnesses for the printed expressions; see `## Formalization Notes`.

## Module Map

All modules are exported through [`Papers/arxiv_2512_04768.lean`](Papers/arxiv_2512_04768/):

| Module | Mathematical Scope | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2512_04768/Defs.lean) | Carrier bridges, Bohr–Rogosinski functionals, Möbius closed forms, Schwarz–Pick derivative bound (Eq. (2.4)) | `isDiskSchur_iff_isBoundedByOneOnDisc`, `bohrTail`, `refinedQuadTerm`, `pseudoAreaRatio`, `IsDiskSchur.norm_add_norm_deriv_mul_le` |
| [`AreaBounds.lean`](Papers/arxiv_2512_04768/AreaBounds.lean) | Radial $L^2$ Parseval, Rogosinski $L^2$ subordination, Kayumov–Ponnusamy $S_r / \pi$ (Eq. (2.1)), Ismagilov $S_r / (\pi - S_r)$ (Eq. (1.5)), $r = 4/5$ counterexample | `circleAverage_norm_sq_eq_tsum`, `IsDiskSchur.diskDirichletArea_div_pi_le`, `IsDiskSchur.pseudoAreaRatio_le`, `counterexample_pseudoAreaRatio_gt_inv_sqrt_two` |
| [`AlgebraicOptimaBase.lean`](Papers/arxiv_2512_04768/AlgebraicOptimaBase.lean) | Pell brackets for $\sqrt{17}$, polynomial root-isolation and quotient-extrema calculus, critical radius $r_0 = (\sqrt{17} - 3) / 4$, Theorem C/D majorants | `sqrt17_bounds`, `quotient_optima`, `sub_mul_nonneg_of_quot_stationary`, `bohrRogosinskiSharpRadius`, `bohrRogosinskiDerivMajorant_le_one` |
| [`AlgebraicOptimaF.lean`](Papers/arxiv_2512_04768/AlgebraicOptimaF.lean) | Real-variable optima, sharp weights $\lambda_1 \in (18.6095, 18.6096)$, $\lambda_2 \in (16.4617, 16.4618)$, and Cauchy–Schwarz branches for Theorem F | `ismagilovRootOne`, `ismagilovLambdaOne`, `ismagilovOneMajorant_le_one`, `ismagilovRootTwo`, `ismagilovLambdaTwo`, `ismagilovTwoMajorant_rounded_gt_one` |
| [`AlgebraicOptimaHuang.lean`](Papers/arxiv_2512_04768/AlgebraicOptimaHuang.lean) | Algebraic majorants for Theorem G and sharp weights $\lambda_1^H \in (14.796996, 14.796997)$, $\lambda_2^H \in (13.966086, 13.966087)$ for Huang et al. | `thmG_one_main_le_one`, `thmG_two_main_le_one`, `huangLambdaOne_bounds`, `huangOneMajorant_printed_lt_one`, `huangLambdaTwo_bounds`, `huangTwoMajorant_printed_gt_one` |
| [`AlgebraicOptimaThm21.lean`](Papers/arxiv_2512_04768/AlgebraicOptimaThm21.lean) | Degree-12 stationary root $a_* \in (0.600975, 0.600976)$, optimal weight $\lambda \in (18.0214, 18.0215)$, majorant calculus, and printed formalization notes witnesses for Theorem 2.1 | `psiOneStar`, `bohrRogosinskiAreaRoot`, `bohrRogosinskiAreaLambda`, `areaMajorant_le_one`, `printed_lambda_lt_zero`, `areaMajorant_rounded_18_0215_gt_one` |
| [`AlgebraicOptimaThm22.lean`](Papers/arxiv_2512_04768/AlgebraicOptimaThm22.lean) | Degree-12 stationary root $a_{**} \in (0.565671, 0.565672)$, optimal weight $\mu \in (16.0824, 16.0825)$, majorant calculus, and printed formalization notes witnesses for Theorem 2.2 | `psiTwoStar`, `bohrRogosinskiPseudoAreaRoot`, `bohrRogosinskiPseudoAreaMu`, `pseudoAreaMajorant_le_one`, `printed_mu_lt_eight`, `polyE3_at_zero_lt` |
| [`ClassicalBounds.lean`](Papers/arxiv_2512_04768/ClassicalBounds.lean) | Classical Bohr (Eq. (1.1)), Tomić/Ponnusamy §1 remarks, Rogosinski Theorem A, Bohr–Rogosinski Theorem B, Theorem E | `bohr_inequality_of_isBoundedHolomorphicOn`, `thmA_rogosinski`, `thmB_one`, `thmB_two`, `thmE_one`, `thmE_two` |
| [`AreaBohrBounds.lean`](Papers/arxiv_2512_04768/AreaBohrBounds.lean) | Section 1.2 Theorem F, Huang–Liu–Ponnusamy quadratic area inequalities, and Theorem G | `theoremF_one`, `theoremF_two`, `theoremF_two_printed_erratum`, `huang_one`, `huang_two`, `theoremG_one`, `theoremG_two` |
| [`MainResults.lean`](Papers/arxiv_2512_04768/MainResults.lean) | Lemma A, Theorems C and D, Theorem 2.1, Theorem 2.2, attainment, sharpness, formalization notes, and joint non-vacuity | `lemmaA_refinedBohrTail`, `theorem_C`, `theorem_D`, `thm21_bohrRogosinski_area`, `thm22_bohrRogosinski_pseudoArea`, `nonvacuity_bohrRogosinski_witness` |

## Canonical Source-to-Lean Map

- **Section 1**: Classical Bohr (Eq. (1.1)), Tomić ($|a_0| = 0$ and $|a_0|^2 + B_1$) and Ponnusamy ($\sqrt{5} - 2$) remarks -> `bohr_inequality_of_isBoundedHolomorphicOn`, `bohr_inequality_of_isDiskSchur`, `one_lt_bohrMajorantSum_diskMoebiusSub_iff`, `bohrMajorantSum_le_one_of_apply_zero_eq_zero`, `norm_zero_sq_add_bohrTail_one_le_one`, `norm_add_bohrTail_one_le_one`.
- **Section 1.1**: Theorem A (Eq. (1.2)) -> `thmA_rogosinski`, `thmA_rogosinski_sharp`; Bohr–Rogosinski sum (Eq. (1.3)) -> `bohrRogosinskiSum_eq_norm_add_bohrTail`; Theorem B -> `thmB_one`, `thmB_one_sharp`, `thmB_two`, `thmB_two_sharp`; Theorem C & Theorem D -> `theorem_C`, `theorem_C_sharp`, `theorem_D`, `theorem_D_sharp`.
- **Section 1.2**: Theorem E -> `thmE_one`, `thmE_two` (+ radius/constant sharpness); Theorem F (with extremal Möbius map Eq. (1.4)) -> `theoremF_one`, `theoremF_two` (+ attainment/sharpness/formalization note); Huang–Liu–Ponnusamy displays -> `huang_one`, `huang_two` (+ attainment/sharpness/formalization notes); Pseudo-area inequality (Eq. (1.5)) -> `IsDiskSchur.pseudoAreaRatio_le`, `counterexample_pseudoAreaRatio_gt_inv_sqrt_two`; Theorem G -> `theoremG_one`, `theoremG_two` (+ sharpness).
- **Section 2**: Kayumov–Ponnusamy area bound (Eq. (2.1)) -> `IsDiskSchur.diskDirichletArea_div_pi_le`; Lemma A -> `lemmaA_refinedBohrTail`, `lemmaA_refinedBohrTail_two`; Theorem 2.1 (Eq. (2.2), Eq. (2.5)) -> `thm21_bohrRogosinski_area`, `thm21_bohrRogosinski_area_eq`, `thm21_bohrRogosinski_area_sharp`, plus `thm21_*` formalization notes witnesses; Theorem 2.2 (Eq. (2.3), Eq. (2.6)) -> `thm22_bohrRogosinski_pseudoArea`, `thm22_bohrRogosinski_pseudoArea_eq`, `thm22_bohrRogosinski_pseudoArea_sharp`, `thm22_bohrRogosinski_pseudoArea_radius_sharp`, plus `thm22_printed_psiTwoStar_strict` and `polyE3_at_zero_lt`.
