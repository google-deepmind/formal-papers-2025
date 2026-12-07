# Linear Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Avinash Khare and Avadh Saxena, *Linear Superposition of Quadratic
Functions in a Fifth Order KdV-Type Equation* (`arXiv:2512.12173v1`).

## Formalization Notes

Formalization notes for Avinash Khare and Avadh Saxena, *Linear Superposition of Quadratic
Functions in a Fifth Order KdV-Type Equation* (`arXiv:2512.12173v1`, compiled source
`quadsup3.tex`).

1. **Missing $\eta^4$ scaling factor in the travelling-wave ODE (Section 1, Eq. (3), `quadsup3.tex:98`)**
   - **Printed statement**:
     $$-v u_y + \alpha u^2(y) u_y + \beta \eta^2 u_{yyy} + \gamma u_{yyyyy} = 0\,.$$
   - **Note**: Substituting the moving ansatz $y = \eta(x - v t)$ (Eq. (2)) into the
     fifth-order KdV-type PDE $u_t + \alpha u^2 u_x + \beta u_{xxx} + \gamma u_{xxxxx} = 0$
     (Eq. (1)) yields
     $$-\eta v u_y + \alpha \eta u^2 u_y + \beta \eta^3 u_{yyy} + \gamma \eta^5 u_{yyyyy} = 0\,.$$
     Dividing by $\eta \ne 0$ gives $+\gamma \eta^4 u_{yyyyy}$ rather than $+\gamma u_{yyyyy}$.
     All subsequent parameter relations in Eqs. (6)–(40) of the preprint use the $\gamma \eta^4$
     scaling.
   - **Formalization & counterexample**: `travellingWaveODEOperator` in
     `Papers/arxiv_2512_12173/Defs.lean` includes $\gamma \eta^4$. A counterexample to the
     unscaled formula at $\eta = 2$ is proved in
     `Papers.arxiv_2512_12173.counterexample_eq3_missing_eta_pow_four`
     (`Papers/arxiv_2512_12173/Errata.lean`).

2. **Missing $\gamma \eta^4$ factor in $\beta \eta^2$ for Solution IV (Section 2, Eq. (12), `quadsup3.tex:167`)**
   - **Printed statement**:
     $$\alpha A^2 = 360 \gamma \eta^4\,, \quad \beta \eta^2 = 10(2m - 1)\,, \quad v = [11 + 64 m(1 - m)]\gamma \eta^4\,.$$
   - **Note**: The factor $\gamma \eta^4$ is omitted on the right-hand side of the
     $\beta \eta^2$ relation; dimensional scaling of the travelling-wave ODE (and agreement with
     Eq. (16) at $m = 1$) requires $\beta \eta^2 = 10(2m - 1)\gamma \eta^4$.
   - **Formalization & counterexample**: `IsSolIVParams` in
     `Papers/arxiv_2512_12173/SingleSolutions.lean` uses $\beta \eta^2 = 10(2m - 1)\gamma \eta^4$,
     and `Papers.arxiv_2512_12173.counterexample_eq12_missing_gamma_eta_pow_four`
     (`Papers/arxiv_2512_12173/Errata.lean`) verifies that the unscaled expression fails the
     travelling-wave ODE when $\eta = 2$.

3. **Missing $\gamma \eta^4$ in $\beta \eta^2$ and $11$ vs. $11 m^2$ in $v$ for Solution V (Section 2, Eq. (14), `quadsup3.tex:179`)**
   - **Printed statement**:
     $$\alpha A^2 = 360 \gamma \eta^4\,, \quad \beta \eta^2 = 10(2 - m)\,, \quad v = [11 - 64(1 - m)]\gamma \eta^4\,.$$
   - **Note**: First, $\beta \eta^2$ omits the factor $\gamma \eta^4$ (requiring
     $\beta \eta^2 = 10(2 - m)\gamma \eta^4$). Second, substituting
     $u(y) = A m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$ into the travelling-wave ODE yields
     $v = [11 m^2 - 64(1 - m)]\gamma \eta^4$ rather than $[11 - 64(1 - m)]\gamma \eta^4$ (both
     expressions coincide at the hyperbolic limit $m = 1$, giving $v = 11 \gamma \eta^4$ in
     Eq. (16), but differ for $0 \le m < 1$).
   - **Formalization & counterexample**: `IsSolVParams` in
     `Papers/arxiv_2512_12173/SingleSolutions.lean` uses the exact coefficients, and
     `Papers.arxiv_2512_12173.counterexample_eq14_velocity_m_sq`
     (`Papers/arxiv_2512_12173/Errata.lean`) proves that the printed velocity fails the
     travelling-wave ODE at $k = 1/2$ ($m = 1/4$) even when $\gamma = \eta = 1$.

4. **Sign in velocity $v$ for Solutions XI and XVI (Section 4, Eqs. (26) and (36), `quadsup3.tex:277,352`)**
   - **Printed statement**: Both Eq. (26) (Solution XI) and Eq. (36) (Solution XVI) print
     $$v = -[4 - 11 m(1 - m)]\gamma \eta^4\,.$$
   - **Note**: Direct differentiation of
     $u(y) = A\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m) + i B m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$
     and
     $u(y) = A m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m) + i B\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)$
     with $B = \pm A$ yields
     $$v = -[4 + 11 m(1 - m)]\gamma \eta^4\,.$$
   - **Formalization & counterexample**: `IsSolXIParams`
     (`Papers/arxiv_2512_12173/PTPositiveSuperpositions.lean`) and `IsSolXVIParams`
     (`Papers/arxiv_2512_12173/PTNegativeSuperpositions.lean`) use
     $v = -[4 + 11 m(1 - m)]\gamma \eta^4$, and
     `Papers.arxiv_2512_12173.counterexample_eq26_velocity_sign` and
     `Papers.arxiv_2512_12173.counterexample_eq36_velocity_sign`
     (`Papers/arxiv_2512_12173/Errata.lean`) verify that the printed formula fails the
     travelling-wave ODE at $k = 1/2$ ($m = 1/4$).

5. **Typographical section label (`quadsup3.tex:307`)**
   - Solution XIV is headed `Solution IXV` in the source TeX (`quadsup3.tex:307`), while
     `quadsup3.tex:371` refers to it as `XIV`. In Lean it is named `solutionXIV` / `IsSolXIVParams`
     with the source label noted in its docstring.

6. **Section 2 velocity-sign remarks for Solutions II and V (`quadsup3.tex:155-156`, `quadsup3.tex:195-196`)**
   - **Printed statements**: After Solution III (`quadsup3.tex:155-156`), the text states that for
     Solutions I, II, and III, $\alpha, \beta, v$ share the same sign, opposite to $\gamma$. After
     Solution VI (`quadsup3.tex:195-196`), the text states that for Solutions V, VI, and IV (in
     case $m > 1/2$), $\alpha, \beta, \gamma, v$ all have the same sign.
   - **Note**: While these statements hold unconditionally for real parameters ($A \ne 0$,
     $\eta \ne 0$, $\gamma \ne 0$, $0 \le m \le 1$) in Solutions I, III, and VI (and for Solution IV
     when $m > 1/2$), the velocity $v$ reverses sign for smaller values of $m$ in Solutions II
     and V:
     - In Solution II, $v = -[86m - 11(1 + m^2)]\gamma\eta^4$ has opposite sign to $\gamma$
       ($v\gamma < 0$) if and only if $m > (43 - 24\sqrt{3})/11 \approx 0.1301$ (for
       $0 \le m < (43 - 24\sqrt{3})/11$, $v$ shares the sign of $\gamma$, and $v = 0$ at the
       threshold).
     - In Solution V, the true velocity $v = [11m^2 - 64(1 - m)]\gamma\eta^4$ shares the sign of
       $\gamma$ ($v\gamma > 0$) if and only if $m > (24\sqrt{3} - 32)/11 \approx 0.8699$ (for
       $0 \le m < (24\sqrt{3} - 32)/11$, $v$ has sign opposite to $\gamma$, and $v = 0$ at the
       threshold; even for the printed expression $[11 - 64(1 - m)]\gamma\eta^4$, $v\gamma \le 0$
       for $0 \le m \le 53/64 \approx 0.8281$).
   - **Formalization & counterexamples**: `sign_relation_solI_II_III` and
     `sign_relation_solIV_V_VI` (together with `sign_relation_solI`–`sign_relation_solVI`) in
     `Papers/arxiv_2512_12173/SingleSolutions.lean` instantiate `IsSolIParams`–`IsSolVIParams` and
     prove these sharp equivalence thresholds. Concrete counterexamples at $k = 1/4$ ($m = 1/16$)
     for Solution II and $k = 7/8$ ($m = 49/64 > 1/2$) for Solution V are proved in
     `Papers.arxiv_2512_12173.counterexample_solII_velocity_sign` and
     `Papers.arxiv_2512_12173.counterexample_solV_velocity_sign`
     (`Papers/arxiv_2512_12173/Errata.lean`).

## Source & Attribution

- **Title**: *Linear Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation*
- **Author(s)**: Avinash Khare, Avadh Saxena
- **Copyright**: Copyright © 2025 Avinash Khare, Avadh Saxena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12173 (`arXiv:2512.12173v1`); arXiv nlin.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using `TauCeti.Real.jacobiSn`, `TauCeti.Real.jacobiCn`,
`TauCeti.Real.jacobiDn` (elliptic modulus $k$ with $m = k^2 \in [0, 1)$), their hyperbolic
degeneration theorems as $k \to 1^-$, and `Real.tanh` / `Real.cosh`:

- **PDE and Travelling-Wave Reduction (Section 1, Eqs. (1)–(3))**:
  Formalizes the fifth-order KdV-type equation
  $$u_t + \alpha u(x, t)^2 u_x + \beta u_{xxx} + \gamma u_{xxxxx} = 0\,,$$
  the moving-frame ansatz $y = \eta(x - v t)$, the travelling-wave ODE
  $$-v U_y + \alpha U(y)^2 U_y + \beta \eta^2 U_{yyy} + \gamma \eta^4 U_{yyyyy} = 0\,,$$
  their equivalence for $C^5$ profiles ($\eta \ne 0$), and parity-time reversal invariance
  $\overline{U(-y)} = \varepsilon U(y)$ with PT-eigenvalues $\varepsilon \in \{+1, -1\}$.
- **Six Single-Term Quadratic Solutions (Section 2, Eqs. (5)–(16))**:
  Formalizes Solutions I–VI ($\mathrm{dn}^2$, $\sqrt{m}\,\mathrm{cn}\,\mathrm{dn}$,
  $\mathrm{sech}^2$, $\sqrt{m}\,\mathrm{sn}\,\mathrm{dn}$, $m\,\mathrm{sn}\,\mathrm{cn}$, and
  $\mathrm{sech}\tanh$), their travelling-wave ODE and full PDE satisfaction, pointwise
  convergence as $k \to 1^-$ ($m = k^2 \to 1^-$) to the hyperbolic Solutions III and VI,
  PT-invariance eigenvalues, and parameter sign relations.
- **Two Real Quadratically Superposed Periodic Solutions (Section 3, Eqs. (17)–(20))**:
  Formalizes Solutions VII and VIII for both $B = A$ and $B = -A$ ($B^2 = A^2$), proving ODE
  and full PDE satisfaction as well as PT-symmetry eigenvalues.
- **Eight Complex PT-Invariant Periodic Solutions and Two Hyperbolic Limits (Section 4, Eqs. (21)–(40))**:
  Formalizes Solutions IX–XIII (PT-eigenvalue $+1$) and Solutions XIV–XVIII (PT-eigenvalue
  $-1$, with Solution XIV labeled "Solution IXV" in the preprint) for both $B = A$ and
  $B = -A$, their pointwise limits as $k \to 1^-$ to Solutions XIII and XVIII, and the
  $\alpha \leftrightarrow -\alpha$ parameter duality between the two families.
- **Source Discrepancies**:
  Five typographical omissions/sign discrepancies in Eqs. (3), (12), (14), (26), and (36) and
  the Section 2 velocity-sign threshold qualifications for Solutions II and V of
  `arXiv:2512.12173v1` are amended in the main statements and documented with compiling
  counterexamples in `## Formalization Notes` and `Papers/arxiv_2512_12173/Errata.lean`.

## Module Map

- `Papers/arxiv_2512_12173/Defs.lean`: fifth-order KdV PDE (Eq. (1)), moving ansatz (Eq. (2)),
  travelling-wave ODE (Eq. (3)), PDE–ODE reduction, and PT-invariance definitions.
- `Papers/arxiv_2512_12173/QuadraticBasis.lean`: unified differential/algebraic triple
  $(s, c, d)$ for Jacobi elliptic ($m = k^2$) and hyperbolic ($m = 1$) functions, together
  with 1st, 3rd, and 5th derivatives of the four quadratic basis functions.
- `Papers/arxiv_2512_12173/SingleSolutions.lean`: Section 2 Solutions I–VI, hyperbolic limits
  $k \to 1^-$, PT-eigenvalues, and parameter sign relations.
- `Papers/arxiv_2512_12173/RealSuperpositions.lean`: Section 3 real quadratically superposed
  Solutions VII and VIII ($B = \pm A$).
- `Papers/arxiv_2512_12173/PTPositiveSuperpositions.lean`: Section 4 complex PT-invariant
  Solutions IX–XIII with PT-eigenvalue $+1$ and hyperbolic limits as $k \to 1^-$.
- `Papers/arxiv_2512_12173/PTNegativeSuperpositions.lean`: Section 4 complex PT-invariant
  Solutions XIV–XVIII with PT-eigenvalue $-1$, hyperbolic limits as $k \to 1^-$, and
  parameter duality with Solutions IX–XIII.
- `Papers/arxiv_2512_12173/Errata.lean`: concrete counterexamples verifying the repaired
  discrepancies in Eqs. (3), (12), (14), (26), and (36) and the Section 2 velocity-sign
  remarks for Solutions II and V.
