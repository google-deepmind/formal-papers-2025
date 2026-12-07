# On gauge transforms of autonomous ordinary differential equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giuseppe Gaeta and Sebastian Walcher, *On gauge transforms of autonomous ordinary differential equations* (`arXiv:2506.07189v2`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records typographical and sign discrepancies identified in the compiled LaTeX source (`Disauto_Rev.tex`) of Giuseppe Gaeta and Sebastian Walcher, *On gauge transforms of autonomous ordinary differential equations* (`arXiv:2506.07189v2`, DOI `10.1007/s12346-025-01416-6`), together with compiling Lean 4 counterexamples and sharp amended statements.

---

## Source & Attribution

- **Title**: *On gauge transforms of autonomous ordinary differential equations*
- **Author(s)**: Giuseppe Gaeta, Sebastian Walcher
- **Copyright**: Copyright © 2025 Giuseppe Gaeta, Sebastian Walcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07189 (`arXiv:2506.07189v2`); DOI: https://doi.org/10.1007/s12346-025-01416-6; *Qual. Theory Dyn. Syst.* 24, 255 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, remarks, and worked examples in Sections 1–4 of `arXiv:2506.07189v2` are formalized in `Papers/arxiv_2506_07189/` inside `namespace Papers.arxiv_2506_07189` and exported through `Papers/arxiv_2506_07189.lean`.

Six minor typographical, sign, or formula discrepancies in the printed source statements (in Section 2.1 Example 1, Section 4.1 Lemma 1 / Proposition 2, and Section 4.2 Example 3) are documented in `## Formalization Notes`, together with compiling Lean counterexamples and sharp amended theorems.

## Module Map

| Source Section (`arXiv:2506.07189v2`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1–§2 (Eqs. (1)–(2), Remarks 1–2, Example 1) | `Papers/arxiv_2506_07189/Basic.lean` | `gaugeTransform`, `gaugeTransformGL`, `IsGaugeCurve`, `IsGaugeTransform`, `IsLocalGaugeTransformAtZero`, `isGaugeTransform_iff_exists_gl`, `hasDerivAt_mulVec_gaugeTransform_iff`, `hasDerivAt_jet_secondOrderGaugeMatrix`, `deriv_rotatingFrame_eq_add_crossProduct`, `gaugeTransform_planarRotation_linear`, `gaugeTransform_planarRotation_sub_norm_sq_smul`, `gaugeTransform_planarRotation_add_planarQuadField`, `gaugeTransform_planarRotation_id_planarQuadField_ne_displayed` |
| §3.1–§3.3 (Proposition 1, Corollaries 1–2, Remark 3, Straightening, Linear symmetries, Cauchy IVPs) | `Papers/arxiv_2506_07189/Symmetries.lean` | `gaugeConjMap`, `gaugeConjOpenPartialHomeomorph`, `sendsSolutions_gaugeConjMap`, `symmetry_gaugeConjMap_openPartialHomeomorph`, `joint_nonvacuity_symmetry_transport`, `hasDerivAt_gaugeConjMap_flow`, `gaugeConjMap_exp_smul_mulVec`, `lieBracket_gaugeConjMap_gaugeTransform`, `lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_gaugeTransform`, `lieBracket_suspendedConj_suspendedGauge_eq_zero_iff`, `exists_straightening_gaugeConjMap`, `lieBracket_mulVec_eq_zero_iff_sendsSolutionsOn_exp`, `hasDerivAt_exp_conj_gaugeTransform_of_lieBracket_eq_zero`, `cauchy_ivp_gaugeTransform_iff` |
| §4.1 & §4.2 (Eq. (13), amended Lemma 1 & Proposition 2, Proposition 3, Lemma 2, Remarks 4–5, Lemma 3, Proposition 4, Corollary 3, Example 2) | `Papers/arxiv_2506_07189/Identification.lean` | `homogTerm`, `linearPartMatrix`, `eq_iff_forall_homogTerm_eq_of_analyticOnNhd`, `removeLinearPart`, `hasDerivAt_inv_mulVec_removeLinearPart`, `isGaugeTransform_iff_removeLinearPart`, `gaugeTransform_eq_iff_homogTerm`, `linearPart_cond_iff_hasDerivAt`, `exists_isGaugeCurve_linear_eq_gaugeTransform`, `gaugeTransform_mul_inv_zero`, `isGaugeTransform_iff_exists_matrix`, `isGaugeTransform_iff_of_linearPartMatrix_eq_zero`, `isGaugeTransform_const_space_iff`, `not_isGaugeTransform_exp_sq`, `not_isGaugeTransform_removeLinearPartDisplayed` |
| §4.2 (Eq. (20), Proposition 5, Remark 6) | `Papers/arxiv_2506_07189/GenericUniqueness.lean` | `HomogPolyField`, `evalHomogField`, `homogPolyField`, `lieBracketHomog`, `adHomogLinear`, `hasDerivAt_homogTerm_zero_of_exp_conj`, `homogPolyField_deriv_homogTerm_zero`, `genericUniqueHomogSet`, `isOpen_zariski_genericUniqueHomogSet`, `nonempty_genericUniqueHomogSet`, `dense_zariski_genericUniqueHomogSet`, `dense_genericUniqueHomogSet`, `unique_matrix_of_exp_conj`, `unique_matrix_and_curve_of_isLocalGaugeTransformAtZero`, `unique_matrix_and_field_of_isGaugeTransform`, `eq_of_isGaugeTransform_of_homogTerm_eq_generic` |
| §4.2, Example 3 (Eq. (22), explicit solutions, higher-order uniqueness) | `Papers/arxiv_2506_07189/QuadraticExample.lean` | `quadExSystem`, `quadFieldOfCoeffs`, `quadExP2`, `quadExR2`, `evalHomogField_lieBracketHomog_quadExP2`, `lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff`, `quadExP2_mem_genericUniqueHomogSet`, `lieBracketHomog_quadExP2_eq_quadExR2_iff`, `quadExNormalForm`, `quadExSystem_isGaugeTransform_iff`, `hasDerivAt_quadExP2Sol`, `hasDerivAt_quadExGaugeSol`, `hasDerivAt_quadExGaugeSol_normalForm_iff`, `not_hasDerivAt_quadExGaugeSol_normalForm`, `quadExNormalFormDiagSol`, `hasDerivAt_quadExNormalFormDiagSol`, `quadEx_higherOrder_unique`, `joint_nonvacuity_example3` |

## 1. Unscaled Coordinate Change in Linear-Part Removal (Section 4.1, Lemma 1 & Proposition 2)

- **Source location (`arXiv:2506.07189v2`)**: `Disauto_Rev.tex`, Section 4.1, Lemma 1 (Eq. (16)) and Proposition 2.
- **Note**: For $\dot u = q(t, u) = c(t) + C(t) u + \sum_{j \ge 2} q_j(t, u)$ and a fundamental matrix $T(t)$ satisfying $\dot T = C T$, $T(0) = I$, Lemma 1 defines $v(t) := T(t) u(t)$ and Eq. (16) writes
  $$\dot y = \widetilde q(t, y) = c(t) + \sum_{j \ge 2} T(t)^{-1} q_j(t, T(t) y).$$
  Differentiating $T(t) u(t)$ gives $\frac{d}{dt}(T u) = \dot T u + T \dot u = (C T + T C) u + T c + \sum_{j \ge 2} T q_j(t, u)$, which does not cancel $C(t) u$ when $C(t) \ne 0$. Instead, the change of variables $v(t) := T(t)^{-1} u(t)$ satisfies
  $$\dot v = -T^{-1} \dot T T^{-1} u + T^{-1} \dot u = -T^{-1} C u + T^{-1}\Bigl(c + C u + \sum_{j \ge 2} q_j(t, T v)\Bigr) = T(t)^{-1} c(t) + \sum_{j \ge 2} T(t)^{-1} q_j(t, T(t) v),$$
  so the constant term $c(t)$ is also scaled by $T(t)^{-1}$. When $c(t)$ is omitted from the $T(t)^{-1}$ factor, $\widetilde q$ need not even remain a gauge transform when $q$ is one.
- **Lean counterexample (`Papers/arxiv_2506_07189/Identification.lean`)**:
  - `linRemoveCounterexampleQ` defines $q(t, x) = (e^{t^2}, 0) + 2 t x$ on $\mathbb{R}^2$, with fundamental matrix $T(t) = e^{t^2} I_2$ (`linRemoveCounterexampleT`) and global solution $u(t) = (t e^{t^2}, 0)$ (`linRemoveCounterexampleU`).
  - `linRemoveCounterexample_assumptions` verifies all standing and local hypotheses of Lemma 1 and Proposition 2 ($q$ is globally real-analytic, $q$ is a global gauge transform of $(x_1, x_2) \mapsto (1, 0)$ via $T(t)$, $T(0) = I_2$, $\dot T = C(t) T$, and $\dot u = q(t, u)$).
  - `not_hasDerivAt_mulVec_removeLinearPartDisplayed` proves that $t \mapsto T(t) u(t)$ fails to solve the displayed system `removeLinearPartDisplayed` at $t = 1$ ($5 e^2 \ne e$).
  - `not_hasDerivAt_inv_mulVec_removeLinearPartDisplayed` proves that $t \mapsto T(t)^{-1} u(t)$ also fails to solve the unscaled displayed system at $t = 1$ ($1 \ne e$).
  - `not_isGaugeTransform_removeLinearPartDisplayed` and `not_isLocalGaugeTransformAtZero_removeLinearPartDisplayed` prove that `removeLinearPartDisplayed T q` is neither a global gauge transform nor a local gauge transform at zero, giving a counterexample to Proposition 2 for the unscaled formula.
- **Repaired formalization (`Papers/arxiv_2506_07189/Identification.lean`)**:
  - `removeLinearPart T q t y := (T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - linearPartMatrix (q t) *ᵥ (T t *ᵥ y))` (expanding near $y = 0$ as $T(t)^{-1} c(t) + \sum_{j \ge 2} T(t)^{-1} q_j(t, T(t) y)$ in `exists_eball_removeLinearPart_eq_add_tsum`), `hasDerivAt_inv_mulVec_removeLinearPart`, `forall_mem_hasDerivAt_removeLinearPart_iff`, `isGaugeTransform_iff_removeLinearPart`, and `isLocalGaugeTransformAtZero_iff_removeLinearPart`.

---

## 2. Conjugated Quadratic Vector Field in Planar Rotating Frame (Section 2.1, Example 1, Fifth Bullet)

- **Source location (`arXiv:2506.07189v2`)**: `Disauto_Rev.tex`, Section 2.1, Example 1, fifth bullet.
- **Note**: For $\dot{\mathbf{x}} = K \mathbf{x} + \Phi(\mathbf{x})$ with $\Phi(x_1, x_2) = (x_1 x_2, x_2^2) = x_2 \mathbf{x}$ and $\mathbf{w} = R[\vartheta(t)] \mathbf{x}$ where $R[\vartheta] = \begin{pmatrix} \cos\vartheta & -\sin\vartheta \\ \sin\vartheta & \cos\vartheta \end{pmatrix}$, substituting $\mathbf{x} = R[\vartheta]^{-1}\mathbf{w} = (w_1 \cos\vartheta + w_2 \sin\vartheta, -w_1 \sin\vartheta + w_2 \cos\vartheta)$ yields
  $$R[\vartheta] \Phi(R[\vartheta]^{-1} \mathbf{w}) = R[\vartheta] \bigl(x_2 R[\vartheta]^{-1} \mathbf{w}\bigr) = x_2 \mathbf{w} = (-w_1 \sin\vartheta + w_2 \cos\vartheta) \begin{pmatrix} w_1 \\ w_2 \end{pmatrix},$$
  whereas the fifth bullet prints $\Psi(\mathbf{w}) = \bigl(w_1 w_2 + (w_1^2 - w_2^2)\sin\vartheta\cos\vartheta,\; (w_1 \sin\vartheta - w_2 \cos\vartheta)^2\bigr)$.
- **Lean counterexample (`Papers/arxiv_2506_07189/Basic.lean`)**:
  - `planarQuadDisplayedPsi` encodes the printed formula for $\Psi(\mathbf{w})$.
  - `planarRotation_planarQuadField_ne_planarQuadDisplayedPsi` evaluates both expressions at $\vartheta = \pi / 2$ and $\mathbf{w} = (1, 0)$, obtaining $R[\pi/2]\Phi(R[\pi/2]^{-1}(1, 0)) = (-1, 0) \ne (0, 1) = \text{planarQuadDisplayedPsi}(\pi/2, (1, 0))$.
  - `gaugeTransform_planarRotation_id_planarQuadField_ne_displayed` verifies all standing assumptions of Example 1 for the uniform rotation $\vartheta(t) = t$ ($\omega \equiv 1$, $\vartheta(0) = 0$) and $K = 0$, showing that the full gauge transform at $t = \pi/2$ and $\mathbf{w} = (1, 0)$ is $(-1, 1)$, disagreeing with both $L(\pi/2)\mathbf{w} + \Psi(\mathbf{w}) = (0, 2)$ and $\Psi(\mathbf{w}) = (0, 1)$.
- **Repaired formalization (`Papers/arxiv_2506_07189/Basic.lean`)**:
  - `planarRotation_mulVec_planarQuadField_inv_mulVec` proves $R[\vartheta] \Phi(R[\vartheta]^{-1}\mathbf{w}) = (-w_1 \sin\vartheta + w_2 \cos\vartheta)\mathbf{w}$, and `gaugeTransform_planarRotation_add_planarQuadField` gives the complete gauge-transformed vector field.

---

## 3. Three Coefficient Slips in the Planar Quadratic Example (Section 4.2, Example 3, First Bullet)

- **Source location (`arXiv:2506.07189v2`)**: `Disauto_Rev.tex`, Section 4.2, Example 3, first bullet.
- **Note**: For $p_2(x) = (x_1^2 - x_2^2, 2 x_1 x_2)$ and $B = \begin{pmatrix} b_1 & b_2 \\ b_3 & b_4 \end{pmatrix}$, the first bullet correctly computes
  $$[B, p_2](x) = \begin{pmatrix} b_1 x_1^2 - 2 b_3 x_1 x_2 + (b_1 - 2 b_4) x_2^2 \\ b_3 x_1^2 + 2 b_1 x_1 x_2 + (2 b_2 + b_3) x_2^2 \end{pmatrix}.$$
  Equating coefficients $(c_1, \dots, c_6) = (b_1, -2 b_3, b_1 - 2 b_4, b_3, 2 b_1, 2 b_2 + b_3)$ yields the exact range conditions $2 c_1 - c_5 = 0$ and $2 c_4 + c_2 = 0$, together with $b_4 = \frac{1}{2}(c_1 - c_3)$. Three typographical slips appear in the subsequent formulas:
  1. **Range condition**: Prints $2 c_1 - c_5 = 2 c_2 + c_2 = 0$ (which forces $c_2 = 0$) in place of $2 c_1 - c_5 = 2 c_4 + c_2 = 0$.
  2. **Preimage entry $B_{22}$**: Prints $B_{22} = \frac{1}{2}(c_1 + c_3)$ in place of $B_{22} = \frac{1}{2}(c_1 - c_3)$.
  3. **Eigenvalue $\mu$**: Specializing to $r_2(x) = (a_1(0) x_1^2 - a_2(0) x_2^2, 2 a_3(0) x_1 x_2)$ (so $c_1 = a_1(0)$ and $c_3 = -a_2(0)$), the text prints $\mu = a_1(0) + a_2(0)$, omitting the factor $\frac{1}{2}$ in $\mu = \frac{1}{2}(c_1 - c_3) = \frac{1}{2}(a_1(0) + a_2(0))$ (which is needed for the exponent $(2\mu - \lambda) t = a_2(0) t$ in the normal form $q_2(t, x)$).
- **Lean counterexamples (`Papers/arxiv_2506_07189/QuadraticExample.lean`)**:
  - `not_lieBracketHomog_quadExP2_implies_printedRangeCond`: for $B = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, $[B, p_2]$ has coefficients $(0, -2, 0, 1, 0, 1) \in [\mathcal{P}_1, p_2]$, yet $2 c_2 + c_2 = -6 \ne 0$.
  - `lieBracketHomog_quadExP2_eq_not_printedMatrix`: for $B = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$, $[B, p_2]$ has coefficients $(0, 0, -2, 0, 0, 0)$, yet `quadExPrintedMatrix 0 (-2) 0 0` has $(2, 2)$ entry $-1 \ne 1$.
  - `lieBracketHomog_quadExP2_eq_quadExR2_not_printedMu`: for $B = \operatorname{diag}(0, 1)$, $[B, p_2] = r_2$ holds with $(a_1(0), a_2(0), a_3(0)) = (0, 2, 0)$, yet $B_{22} = 1 \ne 2 = a_1(0) + a_2(0)$.
- **Repaired formalization (`Papers/arxiv_2506_07189/QuadraticExample.lean`)**:
  - `lieBracketHomog_quadExP2_eq_quadFieldOfCoeffs_iff`, `lieBracketHomog_quadExP2_eq_quadExR2_iff`, and `quadExSystem_isGaugeTransform_iff`.

---

## 4. Explicit Solution Formula for the Gauge-Transformed Quadratic System (Section 4.2, Example 3, Second Bullet)

- **Source location (`arXiv:2506.07189v2`)**: `Disauto_Rev.tex`, Section 4.2, Example 3, second bullet.
- **Note**: In the first bullet, the homogeneous quadratic gauge transform
  $$q_2(t, y) = \begin{pmatrix} e^{\lambda t} y_1^2 - e^{(2\mu - \lambda) t} y_2^2 \\ 2 e^{\lambda t} y_1 y_2 \end{pmatrix}$$
  arises as the gauge transform by $A(t) = \operatorname{diag}(e^{-\lambda t}, e^{-\mu t})$ of the autonomous system $\dot x = B x + p_2(x)$ with $B = \operatorname{diag}(\lambda, \mu)$, whose linear part $B x$ cancels the drift $\dot A A^{-1} y = -B y$. In the second bullet, multiplying the explicit solution $x(t)$ of $\dot x = p_2(x)$ (with $B = 0$) by $A(t)$ produces
  $$y(t) = \frac{1}{(1 - t v_1)^2 + (t v_2)^2} \begin{pmatrix} e^{-\lambda t} (v_1 - t(v_1^2 + v_2^2)) \\ e^{-\mu t} v_2 \end{pmatrix},$$
  which solves the gauge transform of $\dot x = p_2(x)$ itself, namely
  $$\dot y = \dot A A^{-1} y + A p_2(A^{-1} y) = -\operatorname{diag}(\lambda, \mu) y + q_2(t, y),$$
  rather than $\dot y = q_2(t, y)$ whenever $\operatorname{diag}(\lambda, \mu) y(t) \neq 0$.
- **Lean counterexample (`Papers/arxiv_2506_07189/QuadraticExample.lean`)**:
  - `gaugeTransform_diagExpNegMat_quadExP2` establishes the exact identity $\mathrm{gaugeTransform}(A, p_2)(t, y) = -\operatorname{diag}(\lambda, \mu) y + q_2(t, y)$.
  - `hasDerivAt_quadExGaugeSol_normalForm_iff` proves that away from blow-up $(1 - t v_1)^2 + (t v_2)^2 \neq 0$, `quadExGaugeSol lam mu v` solves $\dot y = q_2(t, y)$ at time $t$ if and only if $\operatorname{diag}(\lambda, \mu) y(t) = 0$.
  - `not_hasDerivAt_quadExGaugeSol_normalForm` instantiates $(\lambda, \mu) = (1, 2)$, $v = (1, 1)$, and $t = 0$, verifying $(1 - 0 \cdot v_1)^2 + (0 \cdot v_2)^2 \neq 0$ and `quadExGaugeSol 1 2 ![1, 1] 0 = ![1, 1]` while proving `¬ HasDerivAt (quadExGaugeSol 1 2 ![1, 1]) (quadExNormalForm 1 2 0 (quadExGaugeSol 1 2 ![1, 1] 0)) 0`.
- **Repaired formalization (`Papers/arxiv_2506_07189/QuadraticExample.lean`)**:
  - `hasDerivAt_quadExGaugeSol` proves that `quadExGaugeSol lam mu v` solves the gauge transform `gaugeTransform A p₂` of $\dot x = p_2(x)$.
  - In the isotropic case $\lambda = \mu$ (where $q_2(t, y) = e^{\lambda t} p_2(y)$ corresponds to $\dot w = \lambda w + w^2$ in $\mathbb{C}$), `quadExNormalFormDiagSol` defines $y(t) = x(\tau(t))$ with $\tau(t) = t$ for $\lambda = 0$ and $\tau(t) = (e^{\lambda t} - 1)/\lambda$ for $\lambda \neq 0$, and `hasDerivAt_quadExNormalFormDiagSol` proves that $y(t)$ solves $\dot y = q_2(t, y)$ with $y(0) = v$ away from blow-up.
