# A New Family of Integrable Differential Systems in Arbitrary Dimension (`arXiv:2501.17946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. D. García-Saldaña, A. Gasull, and S. Rebollo-Perdomo, *"A new family of integrable differential systems in arbitrary dimension"* (`arXiv:2501.17946v1`, `arXiv math.DS`, 2025).

## Scope

- **Scope**: Formalizes all compiled mathematical results in `main.tex` (`arXiv:2501.17946v1`), including Theorem 1, Lemma 1, Corollaries 1–2, Remarks 1–5, and Examples 1–17 across Sections 1–5, together with adjusted formulations and compiling counterexamples for minor sign, regularity-bound, and typographical slips documented in `## Formalization Notes`.

## Repository & Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2501_17946` across the concrete leaf modules under `Papers/arxiv_2501_17946/`. General autonomous-integrability and flow-box straightening prerequisites reside in `PaperLib/Dynamics/Flow/AutonomousIntegrability/`.

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Dynamics/Flow/AutonomousIntegrability/Defs.lean`: Coordinate partial derivatives, coordinate Jacobian matrices, first integrals (`IsFirstIntegralOn`, `IsLocallyFirstIntegralAt`), functional and dense independence (`IsFunctionallyIndependentOn`, `IsDenselyIndependentOn`), dimension-preserving maps (`PreservesDimensionOn`), complete integrability (`IsCompletelyIntegrableOn`, `IsLocallyCompletelyIntegrableAt`), and polynomial first integrals (`IsPolynomiallyFirstIntegralOn`, `IsPolynomiallyCompletelyIntegrableOn`).
- `PaperLib/Dynamics/Flow/AutonomousIntegrability/Straightening.lean`: Real-analytic and $C^k$ ($1 \le k \le \omega$) flow-box straightening near non-singular points (`exists_openPartialHomeomorph_fderiv_eq_const_of_analyticAt`, `exists_openPartialHomeomorph_fderiv_eq_const_withTop`, `exists_flowBox_firstIntegrals_of_ne_zero`).
- `PaperLib/Dynamics/Flow/AutonomousIntegrability/Pullback.lean`: Chain rules for adjugate pullbacks $R(\mathbf{x})\,\mathrm{adj}(D\bm{\Phi}(\mathbf{x}))\,\mathbf{G}(\bm{\Phi}(\mathbf{x}))$, Inverse Function Theorem and Sard zero-measure preimage criteria for `PreservesDimensionOn`, dense and full-measure independence under pullbacks, and local/global $C^k$ and $C^\omega$ pullback integrability theorems.

### Paper Modules (`Papers/arxiv_2501_17946/`)

- `Papers/arxiv_2501_17946/FatCantor.lean`: Explicit closed, nowhere dense, perfect symmetric fat Cantor set `fatCantorSet ⊆ [-1, 1]` containing `0` with positive measure on every neighborhood of `0`, global $C^\infty$ nonnegative bump function `fatBump` vanishing precisely on `fatCantorSet` with `deriv fatBump` vanishing on `fatCantorSet` and nonzero on a dense subset (`deriv_fatBump_eq_zero_of_mem`, `dense_deriv_fatBump_ne_zero`), and the Rolle-vanishing lemma `fatCantor_partialDeriv_zero_vanish`.
- `Papers/arxiv_2501_17946/PowerHelpers.lean`: Regularity and differentiation API for truncated powers `posPow`, absolute real powers `|x| ^ p`, and signed/absolute real powers `signedOrAbsRpow`, plus coordinate gradient and complete-integrability bridges on `Fin n → ℝ`.
- `Papers/arxiv_2501_17946/MainResults.lean`: Theorem 1 (`theoremOne_part_i`, `theoremOne_part_ii_dense`, `theoremOne_part_ii_repaired_*`, `theoremOne_part_iii_repaired_*`, `theoremOne_fatCantor_counterexample`), Remarks 1–4 (`remarkOne_*`, `remarkTwo_*`, `remarkThree_*`, `remarkFour_*`), Lemma 1 (`lemmaOne_preservesDimensionOn`), Corollary 1 (`corollaryOne_planar_*`), Remark 5 (`planarOneForm`, `remarkFive_*`), and Corollary 2 (`corollaryTwo_space_*`).
- `Papers/arxiv_2501_17946/PlanarAnalyticSystems.lean`: Section 3 planar examples—Example 1 (`kolmogorov2DField`), Example 2 (`ex2Field`), Example 4 (`loudField`), and Example 5 (`lienardField`).
- `Papers/arxiv_2501_17946/PlanarPowerLotkaVolterra.lean`: Section 3 planar examples—Example 3 (`ex3Field`), Example 6 (`ex6Field`), Example 7 (`ex7Field`), and Example 8 (`ex8Field`).
- `Papers/arxiv_2501_17946/SpaceSystems.lean`: Section 4 three-dimensional examples—Example 9 (`kolmogorov3DField`), Example 10 (`kolmogorov3D2Field`), Example 11 (`rosslerField`), Example 12 (`rikitakeField`), and Example 14 (`degenerate3DField`).
- `Papers/arxiv_2501_17946/SpaceLotkaVolterra.lean`: Section 4 three-dimensional Lotka–Volterra family—Example 13 (`lv3DField`, `tendsto_lv3DR1_atTop_of_one_lt`, `tendsto_lv3DR2_atTop_of_lt_one`, `lv3DH2_gt_gt_not_contDiff_two_erratum`).
- `Papers/arxiv_2501_17946/HigherDimSystems.lean`: Section 5 higher-dimensional examples—Example 15 (`kolmogorov4DField`), Example 16 (`nilpotent4DField`), and Example 17 (`kolmogorovFamilyField`, `isLocallyCompletelyIntegrableAt_kolmogorovFamilyField`, `isLocallyCompletelyIntegrableAt_kolmogorovFamilyField_two`).

## Formalization Notes

The notes below record discrepancies between printed statements in `main.tex` (`arXiv:2501.17946v1`) and verified mathematical behavior under the paper's standing assumptions, together with the corresponding Lean 4 counterexample theorems and amended formulations in `namespace Papers.arxiv_2501_17946`.

### 1. Remark 1(i) (`main.tex` line 274): Sign in Reduced Vector Field

- **Printed statement**: With $\mathbf{G}(u, v) = (1, 2u)^T$ and $\bm{\Phi}(x, y) = (x, -x^2 + k)$, the text states that $I(u, v) = u^2 + v$ is a first integral of $\dot{\mathbf{u}} = \mathbf{G}(\mathbf{u})$ while $H(x, y) = (I \circ \bm{\Phi})(x, y) \equiv k$ is not.
- **Note**: For $\mathbf{G}(u, v) = (1, 2u)^T$ and $I(u, v) = u^2 + v$, $\nabla I(u, v) \cdot \mathbf{G}(u, v) = 2u \cdot 1 + 1 \cdot 2u = 4u$, which is nonzero whenever $u \neq 0$.
- **Counterexample & repair (`Papers/arxiv_2501_17946/MainResults.lean`)**:
  - `remarkOne_part_i_erratum` proves $\nabla I(u, v) \cdot (1, 2u) = 4u$ and `¬ IsFirstIntegralOn 1 (fun u ↦ ![1, 2 * u 0]) (fun u ↦ u 0 ^ 2 + u 1) Set.univ`.
  - `remarkOne_part_i_repaired` proves that replacing $\mathbf{G}(u, v)$ by $(1, -2u)^T$ makes $I(u, v) = u^2 + v$ a polynomial first integral of $\mathbf{G}$ while $(I \circ \bm{\Phi})(x, y) \equiv k$ is constant and hence not a first integral of the pulled-back system.

### 2. Remark 1(ii) (`main.tex` lines 276–279): Second First Integral $I_2$

- **Printed statement**: With $\mathbf{G}(u, v, w) = (0, v, -w)^T$, $\bm{\Phi}(x, y, z) = (yz, y, z)$, $I_1(u, v, w) = u$, and $I_2(u, v, w) = uv$, the text states that $I_1$ and $I_2$ are functionally independent first integrals of $\dot{\mathbf{u}} = \mathbf{G}(\mathbf{u})$ and $H_1(\mathbf{x}) = (I_1 \circ \bm{\Phi})(\mathbf{x}) = yz$ coincides with $H_2(\mathbf{x}) = (I_2 \circ \bm{\Phi})(\mathbf{x}) = yz$.
- **Note**: For $I_2(u, v, w) = uv$, $\nabla I_2(u, v, w) \cdot \mathbf{G}(u, v, w) = uv$, which equals $1 \neq 0$ at $(1, 1, 1)$, and $(I_2 \circ \bm{\Phi})(1, 2, 1) = 4 \neq 2 = (I_1 \circ \bm{\Phi})(1, 2, 1)$.
- **Counterexample & repair (`Papers/arxiv_2501_17946/MainResults.lean`)**:
  - `remarkOne_part_ii_erratum` verifies $\nabla I_2(1, 1, 1) \cdot \mathbf{G}(1, 1, 1) = 1$ and $(I_2 \circ \bm{\Phi})(1, 2, 1) \neq (I_1 \circ \bm{\Phi})(1, 2, 1)$.
  - `remarkOne_part_ii_repaired` proves that with $I_2(u, v, w) = vw$, both $I_1$ and $I_2$ are functionally independent polynomial first integrals of $\mathbf{G}$ on $\mathbb{R}^3$ whose pullbacks $I_1 \circ \bm{\Phi}$ and $I_2 \circ \bm{\Phi}$ both equal $yz$.

### 3. Theorem 1(ii)–(iii), Remarks 2–3, and Corollaries 1–2 (`main.tex` lines 255–259, 409–432, 484–487, 868–871): Open vs. Full-Measure Non-Degeneracy and Regularity Inequality

- **Printed statement**: Theorem 1(ii)–(iii), Remarks 2–3, and Corollaries 1–2 assert full-Lebesgue-measure functional independence of $(I_j \circ \bm{\Phi})$ and local $C^k$ complete integrability assuming only that $\bm{\Phi}$ is $C^k$ and preserves dimension (and in Remark 2, line 416, state $k \ge \min\{\alpha, \beta\}$ for the pullback regularity of a $C^\beta$ system along a $C^\alpha$ map).
- **Note**:
  1. For a general smooth ($C^\infty$) map $\bm{\Phi}$, preserving dimension guarantees that $\{\det(D\bm{\Phi}) \neq 0\}$ is dense (hence dense linear independence of gradients), whereas full-Lebesgue-measure linear independence and local complete integrability require $\{\det(D\bm{\Phi}) \neq 0\}$ to have full Lebesgue measure (which holds automatically when $\bm{\Phi}$ is real-analytic and preserves dimension, or when $\det(D\bm{\Phi}) \neq 0$ on a full-measure open subset as in Lemma 1). Under `PreservesDimensionOn` alone, both literal Theorem 1(ii) and literal Theorem 1(iii) are false even for $C^\infty$ data: taking $\bm{\Phi}(x, y) = (\mathrm{fatBump}(x) + \mathrm{fatBump}(y), y)$, $\mathbf{G}(u, v) = (0, 1)$, $R \equiv 1$, and $I(u, v) = u$ on $\mathbb{R}^2$ gives a dimension-preserving pullback $\mathbf{F}(x, y) = (-\mathrm{fatBump}'(y), \mathrm{fatBump}'(x))$ for which $\nabla(I \circ \bm{\Phi})$ vanishes on $(\mathrm{fatCantorSet})^2$ (which meets every neighborhood of $\mathbf{0}$ in positive measure) and every $C^1$ first integral of $\mathbf{F}$ near $\mathbf{0}$ has vanishing gradient on a positive-measure subset.
  2. In Remark 2 (line 416), composing $C^\beta$ first integrals with a $C^\alpha$ map $\bm{\Phi}$ produces $C^k$ first integrals for $k \le \min\{\alpha, \beta\}$ rather than $k \ge \min\{\alpha, \beta\}$.
- **Formalized results (`Papers/arxiv_2501_17946/MainResults.lean`)**:
  - `theoremOne_fatCantor_counterexample` proves that literal Theorem 1(ii) and literal Theorem 1(iii) both fail under `PreservesDimensionOn` alone, using the explicit $C^\infty$ fat-Cantor witness constructed in `Papers/arxiv_2501_17946/FatCantor.lean`.
  - `theoremOne_part_ii_dense` proves dense gradient independence under `PreservesDimensionOn` alone.
  - `theoremOne_part_ii_repaired_det`, `theoremOne_part_ii_repaired_analytic`, `theoremOne_part_iii_repaired_det`, `theoremOne_part_iii_repaired_analytic`, `remarkTwo_repaired_det`, `remarkTwo_repaired_analytic`, `remarkThree_repaired_det`, `remarkThree_repaired_analytic`, `corollaryOne_planar_repaired_det`, `corollaryOne_planar_repaired_analytic`, `corollaryTwo_space_repaired_det`, and `corollaryTwo_space_repaired_analytic` establish full-measure functional independence and local complete integrability under full-measure nonvanishing Jacobian determinant or real-analyticity, with $k \le \min\{\alpha, \beta\}$ in Remark 2.

### 4. Remark 5 (`main.tex` line 497): Pulled-Back Planar 1-Form

- **Printed statement**: The pullback of $f(u, v)\,\mathrm{d}v - g(u, v)\,\mathrm{d}u$ under $\bm{\Phi} = (\varphi, \psi)$ is printed as $f(\varphi(x, y), \psi(x, y))\,\mathrm{d}(\psi(x, y)) - f(\varphi(x, y), \psi(x, y))\,\mathrm{d}(\varphi(x, y)) = 0$.
- **Note**: The coefficient of $\mathrm{d}(\varphi(x, y))$ is $g(\varphi(x, y), \psi(x, y))$ rather than $f(\varphi(x, y), \psi(x, y))$.
- **Counterexample & repair (`Papers/arxiv_2501_17946/MainResults.lean`)**:
  - `remarkFive_oneForm_pullback` proves the exact pullback identity $\bm{\Phi}^*(f\,\mathrm{d}v - g\,\mathrm{d}u) = (f \circ \bm{\Phi})\,\mathrm{d}\psi - (g \circ \bm{\Phi})\,\mathrm{d}\varphi$.
  - `remarkFive_erratum` exhibits an explicit witness ($f = 1$, $g = 0$, $\varphi(x, y) = x$, $\psi(x, y) = y$) where the printed formula disagrees with $\bm{\Phi}^*(f\,\mathrm{d}v - g\,\mathrm{d}u)$.

### 5. Example 8 (`main.tex` line 833): Sign in Reduced First Integral

- **Printed statement**: With $\mathbf{G}(u, v) = (1, 2u)^T$ and $\bm{\Phi}(x, y) = (x, s(x))$, the text writes that $I(u, v) = u^2 + v$ is a first integral of $\dot{\mathbf{u}} = \mathbf{G}(\mathbf{u})$ and $H(x, y) = (I \circ \bm{\Phi})(x, y) = x^2 + s(x)$ is a first integral of $(\dot{x}, \dot{y}) = (0, 2x - s'(x))$.
- **Note**: As in Remark 1(i), $\nabla(u^2 + v) \cdot (1, 2u) = 4u \neq 0$ for $u \neq 0$. The reduced system $\dot{\mathbf{u}} = (1, 2u)^T$ has first integral $I(u, v) = u^2 - v$, while $H(x, y) = x^2 + s(x)$ is indeed a $C^2$ first integral of $(0, 2x - s'(x))$.
- **Counterexample & repair (`Papers/arxiv_2501_17946/PlanarPowerLotkaVolterra.lean`)**:
  - `not_ex8G_firstIntegralOn_add` proves `¬ IsFirstIntegralOn 1 ex8G (fun u ↦ u 0 ^ 2 + u 1) Set.univ`.
  - `ex8G_firstIntegralOn_univ` proves `IsFirstIntegralOn ⊤ ex8G ex8I Set.univ` for `ex8I u = u 0 ^ 2 - u 1`, and `ex8H_isFirstIntegralOn` proves `IsFirstIntegralOn 2 (ex8Field s) (ex8H s) Set.univ`.

### 6. Example 9 (`main.tex` line 902): Phase-Space Dimension Slip

- **Printed statement**: Line 902 refers to local integrability in "$(\mathbb{R}^2, \mathbf{0})$" for the three-dimensional Kolmogorov system in $\mathbb{R}^3$.
- **Discrepancy & formalization (`Papers/arxiv_2501_17946/SpaceSystems.lean`)**: This is a typographical slip for $(\mathbb{R}^3, \mathbf{0})$; `kolmogorov3DField_locallyCompletelyIntegrable_of_det_ne_zero` and `kolmogorov3DField_locallyCompletelyIntegrable_of_analytic` formalize the result on `Fin 3 → ℝ`.

### 7. Example 13 (`main.tex` lines 1039–1153): Regularity Inequality Direction and Singular Integrating Factors

- **Printed statement**: For the non-rational 3D Lotka–Volterra first integrals $H_2$, lines 1141 and 1151 state $k \ge \min\{[a], [ac]\}$ (and the analogous lower bounds in the remaining parameter regimes), while for $c \neq 1$ the integrating factors are written as $R_1(x, y, z) = \frac{1}{c} z^{1 - c}$ ($c > 1$) and $R_2(x, y, z) = x^{1 - 1/c}$ ($0 < c < 1$).
- **Note**:
  1. For $c > 1$, $1 - c < 0$, so $R_1(x, y, z) = \frac{1}{c} z^{1 - c} \to +\infty$ as $z \to 0^+$ and has no continuous (or $C^1$) extension across $\{z = 0\}$; similarly for $0 < c < 1$, $1 - 1/c < 0$, so $R_2(x, y, z) = x^{1 - 1/c} \to +\infty$ as $x \to 0^+$ and has no continuous extension across $\{x = 0\}$. Under the real-power convention on $\mathbb{R}^3$, the adjugate pullback identities $R_1\,\mathrm{adj}(D\bm{\Phi}_1)\,\mathbf{G}(\bm{\Phi}_1) = \mathbf{F}$ and $R_2\,\mathrm{adj}(D\bm{\Phi}_2)\,\mathbf{G}(\bm{\Phi}_2) = \mathbf{F}$ therefore hold on the open half-spaces $\{0 < z\}$ and $\{0 < x\}$, respectively (and on all of $\mathbb{R}^3$ when $c = 1$), while the $C^k$ complete integrability of `lv3DField` holds globally on all of $\mathbb{R}^3$ (`Set.univ`) via direct differentiation of the globally extended first integrals $(H_1, H_2)$.
  2. Since $|t|^p$ is $C^{\lfloor p \rfloor}$ on $\mathbb{R}$ and fails to be $C^{\lfloor p \rfloor + 1}$ at $t = 0$ when $p \notin \mathbb{Z}$, $H_2$ is $C^k$ on $\mathbb{R}^3$ for $k \le \min\{\lfloor \cdot \rfloor, \lfloor \cdot \rfloor\}$ rather than $k \ge \min\{\lfloor \cdot \rfloor, \lfloor \cdot \rfloor\}$.
- **Counterexample & repair (`Papers/arxiv_2501_17946/SpaceLotkaVolterra.lean`)**:
  - `tendsto_lv3DR1_atTop_of_one_lt` and `tendsto_lv3DR2_atTop_of_lt_one` formally prove the divergence of `lv3DR1` ($z \to 0^+$, $1 < c$) and `lv3DR2` ($x \to 0^+$, $0 < c < 1$), explaining the half-space restriction in `lv3DR1_smul_adjugate_lv3DPhi1_mulVec` and `lv3DR2_smul_adjugate_lv3DPhi2_mulVec`.
  - `lv3DH2_gt_gt_not_contDiff_two_erratum` proves `¬ ContDiff ℝ 2 (lv3DH2GtGt (3 / 2) (Real.sqrt 2))` at $a = 3/2$ and irrational $c = \sqrt{2} \notin \mathbb{Q}^+$ (matching `main.tex` line 1133's non-rationality assumption, with $\min\{\lfloor 3/2 \rfloor, \lfloor \frac{3}{2}\sqrt{2} \rfloor\} = 1$, yet $k = 2 \ge 1$ fails).
  - `lv3DField_isCompletelyIntegrableOn_gt_gt`, `lv3DField_isCompletelyIntegrableOn_gt_lt`, `lv3DField_isCompletelyIntegrableOn_lt_gt`, and `lv3DField_isCompletelyIntegrableOn_lt_lt` prove $C^k$ complete integrability on $\mathbb{R}^3$ for all $1 \le k \le \min\{\lfloor \cdot \rfloor, \lfloor \cdot \rfloor\}$.

### 8. Example 16 (`main.tex` line 1275): Value of $\bm{\Phi}(\mathbf{0})$

- **Printed statement**: Line 1275 states $\bm{\Phi}(\mathbf{0}) = \mathbf{0}$ for $\bm{\Phi}(\mathbf{x}) = (x_1, x_2 + A_1(x_1), x_3 + \frac{1}{d_2} A_2(x_1), x_4 + \frac{1}{d_3} A_3(x_1))$ with $A_i(x_1) = a_i + b_i x_1$.
- **Note**: Evaluating at $\mathbf{0}$ gives $\bm{\Phi}(\mathbf{0}) = (0, a_1, a_2 / d_2, a_3 / d_3)$, which is nonzero whenever $(a_1, a_2, a_3) \neq (0, 0, 0)$. Nevertheless, global polynomial complete integrability on $\mathbb{R}^4$ holds unconditionally because $\bm{\Phi}$ and $\mathbf{G}$ are global polynomial maps with $\det(D\bm{\Phi}(\mathbf{x})) \equiv 1$ and $\mathbf{G}$ has three globally independent polynomial first integrals.
- **Counterexample & repair (`Papers/arxiv_2501_17946/HigherDimSystems.lean`)**:
  - `nilpotent4DPhi_zero_ne_zero` proves `nilpotent4DPhi d₂ d₃ a₁ a₂ a₃ b₁ b₂ b₃ 0 ≠ 0` whenever `a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0`.
  - `isPolynomiallyCompletelyIntegrableOn_nilpotent4DField` establishes global polynomial complete integrability on `Set.univ` for all parameters `(a₁, a₂, a₃, b₁, b₂, b₃)`.

### 9. Example 17 (`main.tex` line 1333): Index Typo in $\dot{x}_2$

- **Printed statement**: Line 1333 prints $\dot{x}_2 = x_2\big(P_{21} G_1(\bm{\Phi}(\mathbf{x})) + P_{22}(1 + G_1(\bm{\Phi}(\mathbf{x})))\big)$.
- **Discrepancy & formalization (`Papers/arxiv_2501_17946/HigherDimSystems.lean`)**: Since $\mathbf{G}(\mathbf{u}) = (G_1(\mathbf{u}), 1 + G_2(\mathbf{u}), \dots, 1 + G_{n-1}(\mathbf{u}), 0)$, the second factor multiplying $P_{22}$ is $1 + G_2(\bm{\Phi}(\mathbf{x}))$, as proved in `kolmogorovFamilyField_apply_of_two_le`.

### 10. Example 17 (`main.tex` lines 1291–1346): Implicit Dimension Bound $n \ge 3$

- **Printed statement**: Lines 1291–1346 define $\mathbf{G}(\mathbf{u}) = (G_1(\mathbf{u}), 1 + G_2(\mathbf{u}), \dots, 1 + G_{n-1}(\mathbf{u}), 0)$ with $G_j(\mathbf{0}) = 0$ for $j = 2, \dots, n - 1$ (and write $\sum_{j=2}^{n-1}$ at line 1337) so that $\mathbf{G}(\mathbf{0}) \neq \mathbf{0}$ holds automatically from the second component $1 + G_2(\mathbf{0}) = 1$.
- **Note**: The automatic non-vanishing $\mathbf{G}(\mathbf{0}) \neq \mathbf{0}$ requires $3 \le n$ (implicitly assumed by the non-empty range $j = 2, \dots, n - 1$); at $n = 2$, $\mathbf{G}(\mathbf{u}) = (G_1(\mathbf{u}), 0)$ satisfies $\mathbf{G}(\mathbf{0}) \neq \mathbf{0}$ only under the extra hypothesis $G_1(\mathbf{0}) \neq 0$.
- **Formalized results (`Papers/arxiv_2501_17946/HigherDimSystems.lean`)**:
  - `isLocallyCompletelyIntegrableAt_kolmogorovFamilyField` formalizes the general theorem for $3 \le n$ without constraining $G_1(\mathbf{0})$.
  - `isLocallyCompletelyIntegrableAt_kolmogorovFamilyField_two` additionally formalizes the boundary case $n = 2$ under the explicit hypothesis `G 0 0 ≠ 0`.

## Source & Attribution

- **Title**: *A new family of integrable differential systems in arbitrary dimension*
- **Author(s)**: J. D. García-Saldaña, A. Gasull, S. Rebollo-Perdomo
- **Copyright**: Copyright © 2025 J. D. García-Saldaña, A. Gasull, S. Rebollo-Perdomo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17946 (`arXiv:2501.17946v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
