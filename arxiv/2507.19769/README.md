# Formalization of `arXiv:2507.19769v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the symmetric $\phi^4$-$\phi^2|\phi|$-$\phi^2$ triple-well field theory, its exact hyperbolic and periodic soliton solutions, and its one-parameter generalized family from Avinash Khare and Avadh Saxena (`arXiv:2507.19769v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Solitons of the Symmetric $ϕ^4$-$ϕ^2 |ϕ|$-$ϕ^2$ Triple Well Model*
- **Author(s)**: Avinash Khare, Avadh Saxena
- **Copyright**: Copyright © 2025 Avinash Khare, Avadh Saxena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19769 (`arXiv:2507.19769v1`); arXiv nlin.PS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2507_19769` and are re-exported by [`Papers/arxiv_2507_19769.lean`](Papers/arxiv_2507_19769/):

1. [`Papers/arxiv_2507_19769/Potential.lean`](Papers/arxiv_2507_19769/Potential.lean) (Sections 1 & 2, Eqs. `(1)`–`(6f)`):
   - Symmetric triple-well potential $V(\phi) = \frac{a}{2}\phi^2 - \frac{|c|}{3}|\phi|^3 + \frac{b}{4}\phi^4$, its derivative $V'(\phi)$, and nonzero critical radii $|\phi_\pm|$.
   - Complete phase classification across Cases I–V, including the subcritical ($c^2 < 4ab$), metastable ($4ab < c^2 < \frac{9}{2}ab$), degenerate ($c^2 = \frac{9}{2}ab$), and broken-symmetry ($c^2 > \frac{9}{2}ab$) regimes in Case I ($a, b > 0$), Case V $V(\phi) \to -\infty$ asymptotics as $\phi \to \pm\infty$, plus formal counterexamples for Case II Eq. `(4)`, Case III strict local maximum at $\phi = 0$, and Case IV non-globality of $\phi = 0$.
   - Ginzburg–Landau energy functional and dimensionless rescaling to $V(\phi) = \frac{\mu}{2}\phi^2 - \frac{1}{3}|\phi|^3 + \frac{1}{4}\phi^4$ with $\mu = ab/c^2$.
2. [`Papers/arxiv_2507_19769/HyperbolicKinks.lean`](Papers/arxiv_2507_19769/HyperbolicKinks.lean) (Section 3.1–3.2, Eqs. `(7)`–`(23a)`):
   - Rescaled field equations Eqs. `(7)` and `(7a)`/`(8)`, nonnegativity equivalence, odd reflection symmetry $\phi \mapsto -\phi$, and comparison with the asymmetric $\phi^4$ potential across $\mu < 2/9$, $\mu = 2/9$, and $2/9 < \mu < 1/4$.
   - Critical kink and antikink solutions at $\mu = 2/9$ (Eqs. `(9)`–`(12)`).
   - Subcritical two-branch kink and antikink solutions via the Bogomolny self-dual relation for $0 < \mu < 2/9$ (Eqs. `(13)`–`(23a)`), including the corrected threshold identity $\tanh[\sqrt{\delta(2\delta - 1)}\,x_0] = \pm[\sqrt{1 - 4\mu} - \frac{1}{3}]^{1/2} / (1 - 4\mu)^{1/4}$ and a formal counterexample to Eq. `(23)`.
3. [`Papers/arxiv_2507_19769/HyperbolicPulses.lean`](Papers/arxiv_2507_19769/HyperbolicPulses.lean) (Section 3.3–3.4, Eqs. `(1.1)`–`(1.14)`):
   - Hyperbolic Pulse Solution I for $0 < \mu < 2/9$ (Eqs. `(1.1)`–`(1.3)`) and its kink–antikink superposition identity for $B = \sinh^2\Delta$.
   - Hyperbolic Pulse Solution II for $2/9 < \mu < 1/4$ (Eqs. `(1.4)`–`(1.14)`), its kink–antikink superposition over the background $D$, and a formal counterexample to the printed prefactor in Eq. `(1.13)`.
4. [`Papers/arxiv_2507_19769/GeneralizedPotential.lean`](Papers/arxiv_2507_19769/GeneralizedPotential.lean) (Section 4.1, Eqs. `(2a)` and `(2.1)`–`(2.8)`):
   - One-parameter generalized potential $V(\phi) = \frac{a}{2}\phi^2 - \frac{|c|}{2n+1}\phi^{2n}|\phi| + \frac{b}{4n}\phi^{4n}$ for $n \ge 1$, its derivative, extrema, degenerate-minima threshold $\mu_c = \frac{2n}{(2n+1)^2}$, Ginzburg–Landau rescaling (with a counterexample to line 568's printed $g = G/(2F_R)$), rescaled field equations, and a counterexample to line 547's exponent $1/(2n+1)$.
5. [`Papers/arxiv_2507_19769/GeneralizedSolitons.lean`](Papers/arxiv_2507_19769/GeneralizedSolitons.lean) (Section 4.2–4.4, Eqs. `(2.9)`–`(2.26)`):
   - Critical kink and antikink solutions at $\mu = \frac{2n}{(2n+1)^2}$ (Eqs. `(2.9)`–`(2.12)`).
   - Generalized Pulse Solution I for $0 < \mu < \frac{2n}{(2n+1)^2}$ (Eqs. `(2.13)`–`(2.15)`), its kink–antikink superposition with corrected prefactor $(n\mu/2)^{1/(2(2n-1))}$, and a formal counterexample to Eq. `(2.15)`.
   - Exact second-derivative formula and counterexample for Eq. `(2.17)`, non-existence proof for Pulse Solution II for all integers $n \ge 2$ (Eqs. `(2.16)`–`(2.26)`), and exact evaluation $D = 2n/(2n+1) \ne 2n$ at $\mu = 2n/(2n+1)^2$ refuting line 706.
6. [`Papers/arxiv_2507_19769/ComplexJacobi.lean`](Papers/arxiv_2507_19769/ComplexJacobi.lean):
   - Complex-argument Jacobi elliptic continuation (`complexJacobiSn`, `complexJacobiCn`, `complexJacobiDn`), real-axis agreement, parity and Pythagorean identities, complex holomorphicity (`hasDerivAt_complexJacobiSn`), reciprocal-modulus extension (`complexJacobiSnExt`), and quarter-period shift identities at $K(k) + i v$ away from $\mathrm{cn}(v, \sqrt{1-k^2}) = 0$ poles.
7. [`Papers/arxiv_2507_19769/PeriodicSolitons.lean`](Papers/arxiv_2507_19769/PeriodicSolitons.lean) (Appendix, Eqs. `(A1)`–`(A16)`):
   - Exact periodic Jacobi elliptic soliton families Solutions AI–AIV at $\mu = 2/9$ for $0 < m < 1$, sign bounds, ODE verification, periodicity with period $4K(\sqrt{m})/\beta$, the $m \to 1^-$ degeneration limit to the hyperbolic kink/antikink, and a formal counterexample to the misprinted line-864 wavenumber in Solution AIII.
8. [`Papers/arxiv_2507_19769/PeriodicSolitonsAV.lean`](Papers/arxiv_2507_19769/PeriodicSolitonsAV.lean) (Appendix, Eqs. `(A17)`–`(A23a)`):
   - Superposed periodic kink–antikink Solution AV at $\mu = 2/9$ for $0 < m < 1$, real Jacobi addition and reciprocal-modulus identities Eqs. `(A19)` and `(A23a)`, proof that line 938 admits no real shift $\Delta \in \mathbb{R}$, construction of the complex shift $\Delta = \pm (K(\sqrt{m}) + i v_0) \in \mathbb{C} \setminus \mathbb{R}$, complex superposition representations Eqs. `(A19)`–`(A22)`, and a formal counterexample to Eq. `(A18)`.

## Scope & Verification

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: All analytical definitions, parameter regimes, exact hyperbolic and elliptic soliton solutions, superposition identities, non-existence proofs, and source discrepancy counterexamples from Sections 1–4 and the Appendix of `arXiv:2507.19769v1` are formalized. Section 2's brief heuristic prose expectations regarding potential soliton existence before Section 3's explicit derivations (`asphi8.tex`, lines 152–153, 158–159, 171–172) are narrative remarks rather than numbered results; the seven PDF figures in `asphi8.tex` are plots of the formalized potential and soliton profiles (with Fig. 3 `kink2.pdf` reflecting the Eq. `(23)` boundary discrepancy).
- **Errata**: See [Formalization Notes](#formalization-notes) for a detailed record of discrepancies in `arXiv:2507.19769v1` and their formal counterexamples.

## Formalization Notes

This document records statements in Avinash Khare and Avadh Saxena, *"Solitons of the Symmetric $\phi^4$-$\phi^2|\phi|$-$\phi^2$ Triple Well Model"* (`arXiv:2507.19769v1`, `asphi8.tex`), whose printed formulas require adjustment under the paper's standing assumptions, together with the corrected statements and formal counterexample theorems in `Papers.arxiv_2507_19769`.

### 1. Case I ($a = 0$) and Case III ($b > 0, a = 0$) Critical-Point Classification at $\phi = 0$ (`asphi8.tex`, lines 128–129 and 151–152)

- **Printed statement**: In Section 2 (`Case I` at $a = 0$, line 129) and (`Case III: b > 0, a = 0`, Eq. `(5)`, line 151), the text calls $\phi = 0$ a point of inflection.
- **Discrepancy**: For $b > 0$ and $c \ne 0$, expanding around $\phi = 0$ gives
  $$V(\phi) - V(0) = \frac{\phi^2}{12}\left(3b\phi^2 - 4|c||\phi|\right) < 0$$
  for every $0 < |\phi| < \frac{4|c|}{3b}$ (for example, at $b = 1, c = 1, d = 0$, $V(\pm 1) = -1/12 < 0 = V(0)$). Hence $\phi = 0$ is a strict local maximum on $\mathbb{R}$, not an inflection point.
- **Formalization**: `Papers.arxiv_2507_19769.tripleWellPotential_caseIII` and `Papers.arxiv_2507_19769.caseIII_strict_local_max` in [`Papers/arxiv_2507_19769/Potential.lean`](Papers/arxiv_2507_19769/Potential.lean).

### 2. Case II ($a < 0, b < 0$) Nonzero Extrema Statement — Eq. `(4)` (`asphi8.tex`, lines 138–143)

- **Printed statement**: In Section 2 (`Case II: b, a < 0`), Eq. `(4)` states that the potential $V(\phi) = \frac{a}{2}\phi^2 - \frac{|c|}{3}|\phi|^3 + \frac{b}{4}\phi^4$ has extrema at $\phi = 0$ and $|\phi| = |\phi_-| = \frac{|c| + \sqrt{c^2 + 4|a|b}}{2b}$, with $|\phi| = \phi_-$ described as a minimum.
- **Discrepancy**: When $a < 0$ and $b < 0$, every term of $V'(\phi) = \phi(a - |c||\phi| + b\phi^2)$ is strictly negative for $\phi > 0$ and strictly positive for $\phi < 0$. Consequently, $V'(\phi) = 0$ holds if and only if $\phi = 0$, the printed denominator $2b$ is negative, and $\phi = 0$ is the unique global maximum of $V$ on $\mathbb{R}$. For example, at $(a, b, c) = (-1, -1, 3)$ (where the discriminant $c^2 + 4|a|b = 5 > 0$ is strictly positive), Eq. `(4)` evaluates to $-(3 + \sqrt{5})/2 < 0$ while no nonzero critical points exist.
- **Formalization**: `Papers.arxiv_2507_19769.tripleWellPotential_caseII` and `Papers.arxiv_2507_19769.caseII_eq4_counterexample` in [`Papers/arxiv_2507_19769/Potential.lean`](Papers/arxiv_2507_19769/Potential.lean).

### 3. Case IV ($a > 0, b = 0$) Global Minimum Claim (`asphi8.tex`, lines 155–159)

- **Printed statement**: In Section 2 (`Case IV: a > 0, b = 0`, line 157), the text states that $\phi = 0$ is an absolute minimum of $V(\phi) = \frac{a}{2}\phi^2 - \frac{|c|}{3}|\phi|^3$.
- **Discrepancy**: When $a > 0$, $b = 0$, and $c \ne 0$, $V(\phi) \to -\infty$ as $|\phi| \to \infty$; explicitly, $V(2a/|c|) = V(0) - \frac{2a^3}{3|c|^2} < V(0)$ (and at $a = 1, c = 1, d = 0$, $V(2) = -2/3 < 0 = V(0)$). Hence $\phi = 0$ is only a strict local minimum rather than an absolute minimum.
- **Formalization**: `Papers.arxiv_2507_19769.tripleWellPotential_caseIV` and `Papers.arxiv_2507_19769.caseIV_not_global_min` in [`Papers/arxiv_2507_19769/Potential.lean`](Papers/arxiv_2507_19769/Potential.lean).

### 4. Subcritical Kink and Antikink Boundary Condition at $\phi = 0$ — Eqs. `(23)` and `(23a)` and Figure 3 (`asphi8.tex`, lines 352–355, 371–374, and 392–399)

- **Printed statement**: For $0 < \mu < 2/9$, evaluating the implicit kink and antikink relations Eqs. `(21)` and `(21a)` at $\phi = 0$ ($u = \delta = \frac{1}{2}(1 + \sqrt{1 - 4\mu})$) is printed in Eqs. `(23)` and `(23a)` as
  $$\tanh\left[\sqrt{\delta(2\delta - 1)}\,x_0\right] = \pm\frac{[\sqrt{1 - 4\mu} - \frac{1}{3}]^{1/2}}{\sqrt{1 - 4\mu}}.$$
- **Discrepancy**: Since $2\delta - 1 = \sqrt{1 - 4\mu}$ and $2\delta(2\delta - 1) - 2(\delta - \frac{1}{3})\delta = \delta(\sqrt{1 - 4\mu} - \frac{1}{3})$, evaluating Eq. `(21)` at $u = \delta$ yields denominator $(1 - 4\mu)^{1/4} = \sqrt{2\delta - 1}$ rather than $\sqrt{1 - 4\mu}$:
  $$\tanh\left[\sqrt{\delta(2\delta - 1)}\,x_0\right] = \pm\frac{[\sqrt{1 - 4\mu} - \frac{1}{3}]^{1/2}}{(1 - 4\mu)^{1/4}}.$$
  At $\mu = 979/10000 < 2/9$, where $\sqrt{1 - 4\mu} = 39/50$, the printed right-hand side equals $\frac{50\sqrt{67/150}}{39} = \sqrt{3350/4563} \approx 0.8568 < 1$, which differs from the true value $\sqrt{67/117} \approx 0.7567$. Correspondingly, Figure 3 (`kink2.pdf`, lines 392–399) at $\mu = 0.0979$ depicts the inaccessible interval $[-x_0, x_0]$ with the Eq. `(23)` cutoff $x_0 \approx 1.54$–$1.55$ rather than the true boundary `subcritX0 (979/10000)` ($< 5/4$, numerically $\approx 1.19$).
- **Formalization**: `Papers.arxiv_2507_19769.tanh_subcritX0`, `Papers.arxiv_2507_19769.subcritX0_lt_five_fourths` (upper bound at $\mu = 979/10000$), and `Papers.arxiv_2507_19769.subcritX0_eq23_counterexample` in [`Papers/arxiv_2507_19769/HyperbolicKinks.lean`](Papers/arxiv_2507_19769/HyperbolicKinks.lean).

### 5. Pulse Solution II Parameter Relation — Eq. `(1.13)` (`asphi8.tex`, line 488)

- **Printed statement**: In Section 3 (`Pulse Solution For 2/9 < \mu < 1/4`), eliminating $D$ and $\beta$ from Eqs. `(1.5)`–`(1.8)` is printed in Eq. `(1.13)` as
  $$\frac{1}{\mu} = \frac{2 y [(2B + 1) - y]^2}{B(B + 1)[3(2B + 1) - 4y]}.$$
- **Discrepancy**: Substituting $D = \frac{y[3(2B + 1) - 4y]}{3[(2B + 1) - y]}$ and $\beta^2 = \frac{y[3(2B + 1) - 4y]}{18 B(B + 1)}$ into $D^2 - D + \mu = 0$ gives prefactor $9$ rather than $2$:
  $$\frac{1}{\mu} = \frac{9 y [(2B + 1) - y]^2}{B(B + 1)[3(2B + 1) - 4y]}.$$
- **Formalization**: `Papers.arxiv_2507_19769.inv_pulseTwoMu_eq` and `Papers.arxiv_2507_19769.pulseTwo_eq1_13_counterexample` in [`Papers/arxiv_2507_19769/HyperbolicPulses.lean`](Papers/arxiv_2507_19769/HyperbolicPulses.lean).

### 6. Generalized Free-Energy Gradient Stiffness — Eq. `(2.5)` (`asphi8.tex`, line 568)

- **Printed statement**: Under the generalized rescaling Eq. `(2.4)`, $F_R = \frac{c^{4n/(2n-1)}}{b^{(2n+1)/(2n-1)}}$ and $\eta = (b/|c|)^{1/(2n-1)}\phi$ for $a, b, c > 0$, line 568 defines the dimensionless gradient coefficient in Eq. `(2.5)` as $g = G / (2 F_R)$.
- **Discrepancy**: Since $\frac{d\phi}{dx} = (|c|/b)^{1/(2n-1)} \frac{d\eta}{dx}$, dividing $(G/2)(d\phi/dx)^2$ by $F_R$ yields
  $$g = \frac{G}{2 F_R}\left(\frac{|c|}{b}\right)^{\frac{2}{2n-1}},$$
  which differs from $G/(2F_R)$ whenever $b \ne |c|$. For example, at $n = 1, G = 2, a = 1, b = 1, c = 2, \phi = 0, d\phi = 1$, $F_T / F_R = 1/16$ whereas Eq. `(2.5)` with $g = G/(2F_R)$ evaluates to $1/64$.
- **Formalization**: `Papers.arxiv_2507_19769.genGinzburgLandauEnergy_rescaling` and `Papers.arxiv_2507_19769.genGinzburgLandauEnergy_line568_counterexample` in [`Papers/arxiv_2507_19769/GeneralizedPotential.lean`](Papers/arxiv_2507_19769/GeneralizedPotential.lean).

### 7. Generalized Pulse Solution I Superposition Prefactor — Eq. `(2.15)` (`asphi8.tex`, line 642)

- **Printed statement**: In Section 4 (`Pulse Solution I`), for $B = \sinh^2\Delta$, Eq. `(2.15)` writes the kink–antikink superposition form with prefactor $(n\mu) / 2^{1/(2n-1)}$.
- **Discrepancy**: Since $A = [\frac{(2B+1)(2n+1)\mu}{2}]^{1/(2n-1)}$ and $\cosh^2\Delta + B = \cosh(2\Delta)$ with $\frac{(2n+1)^2\mu}{2n} = \tanh^2(2\Delta)$, the exact prefactor is $(n\mu / 2)^{1/(2(2n-1))}$:
  $$\phi(x) = \left(\frac{n\mu}{2}\right)^{\frac{1}{2(2n-1)}}\left[\tanh(\beta x + \Delta) - \tanh(\beta x - \Delta)\right]^{\frac{1}{2n-1}}.$$
- **Formalization**: `Papers.arxiv_2507_19769.genPulseOne_tanh_superposition` and `Papers.arxiv_2507_19769.genPulseOne_eq_two_fifteen_counterexample` in [`Papers/arxiv_2507_19769/GeneralizedSolitons.lean`](Papers/arxiv_2507_19769/GeneralizedSolitons.lean).

### 8. Generalized Pulse Solution II Second Derivative — Eq. `(2.17)` (`asphi8.tex`, lines 657–662)

- **Printed statement**: In Section 4.4 (`Pulse Solution II`), Eq. `(2.17)` writes the second derivative $\phi_{xx}$ of the ansatz $\phi(x) = f(x)^{\frac{1}{2n-1}}$ ($f(x) = \frac{D\cosh^2(\beta x)+DB-A}{B+\cosh^2(\beta x)}$) as $\frac{2\beta^2}{(2n-1)^2} P(\cosh^2(\beta x))$, where $P$ is the cubic polynomial bracketed in lines 658–661.
- **Discrepancy**: Exact differentiation yields
  $$\phi_{xx}(x) = \frac{2 A \beta^2}{(2n-1)^2}\left[\frac{D\cosh^2(\beta x)+DB-A}{B+\cosh^2(\beta x)}\right]^{\frac{1}{2n-1}-2} \frac{P(\cosh^2(\beta x))}{\bigl(B + \cosh^2(\beta x)\bigr)^4},$$
  so Eq. `(2.17)` omits the factor $A\,f(x)^{\frac{1}{2n-1}-2}\bigl(B + \cosh^2(\beta x)\bigr)^{-4}$. At $n = 1, B = 1, D = 1, \beta = 1, A = 1, x = 0$, the true second derivative is $\phi_{xx}(0) = 1/2$, whereas the printed Eq. `(2.17)` expression evaluates to $4$.
- **Formalization**: `Papers.arxiv_2507_19769.genPulseTwoEq217Poly`, `Papers.arxiv_2507_19769.genPulseTwoEq217PrintedRHS`, `Papers.arxiv_2507_19769.hasDerivAt_genPulseTwoAnsatz_second`, and `Papers.arxiv_2507_19769.genPulseTwoAnsatz_eq_two_seventeen_counterexample` in [`Papers/arxiv_2507_19769/GeneralizedSolitons.lean`](Papers/arxiv_2507_19769/GeneralizedSolitons.lean).

### 9. Generalized Pulse Solution II Non-Existence for $n \ge 2$ and Line 706 Value — Eqs. `(2.16)`–`(2.26)` (`asphi8.tex`, lines 648–709)

- **Printed statement**: Section 4.4 (`Pulse Solution II`) asserts that the ansatz
  $$\phi(x) = \left[\frac{D\cosh^2(\beta x) + DB - A}{B + \cosh^2(\beta x)}\right]^{\frac{1}{2n-1}}$$
  with $B, D > 0$ solves Eq. `(2.8)` for every integer $n = 1, 2, 3, \dots$, and on line 706 states that $\mu = \frac{2n}{(2n+1)^2}$ yields $D = 2n$.
- **Discrepancy**:
  1. For every integer $n \ge 2$, eliminating the five polynomial coefficient relations obtained from substituting Eq. `(2.16)` into Eq. `(2.8)` yields $2(n-1)(2n-3)((2n+1)D - 2n)((10n-7)D - (4n-3)) = 0$. Neither branch permits admissible parameters $B > 0$, $D > 0$, $\beta \ne 0$, $A \ne 0$, and $D(B+1) - A > 0$: $(2n+1)D = 2n$ forces $3D(2D-1) = 0$ (contradicting $2D - 1 > 0$), while $(10n-7)D = 4n-3$ forces $2D - 1 = -(2n-1)/(10n-7) < 0$ (likewise contradicting $2D - 1 > 0$). Hence no generalized Pulse Solution II exists for any integer $n \ge 2$.
  2. At $\mu = \frac{2n}{(2n+1)^2}$, Eq. `(2.25)` ($D = \frac{1+\sqrt{1-4\mu}}{2}$) evaluates to $D = \frac{2n}{2n+1} \ne 2n$ for all integers $n \ge 1$.
- **Formalization**: `Papers.arxiv_2507_19769.genPulseTwoAnsatz_not_solution`, `Papers.arxiv_2507_19769.genPulseTwoAnsatz_not_solution_n_two`, and `Papers.arxiv_2507_19769.genPulseTwo_line706_crit_D` in [`Papers/arxiv_2507_19769/GeneralizedSolitons.lean`](Papers/arxiv_2507_19769/GeneralizedSolitons.lean).

### 10. Periodic Solution AV Amplitude Relation — Eq. `(A18)` (line 912) and Complex Shift Condition (line 938) (`asphi8.tex`, lines 900–943)

- **Printed statement**: In the Appendix, Eq. `(A18)` states that Solution AV solves Eq. `(8)` at $\mu = 2/9$ with $\beta^2 = \frac{1}{9(1 + m + 6\sqrt{m}}$ and $\beta^2 A^2 = \frac{9\sqrt{m}}{(1 - \sqrt{m})^2}$, and line 938 defines $\Delta$ by $\mathrm{sn}(\sqrt{m}\,\Delta, 1/m) = \pm m^{1/4}$ to match the superposed forms Eqs. `(A20)`–`(A22)`.
- **Discrepancy**:
  1. Substituting $\beta = \frac{1}{3\sqrt{1 + m + 6\sqrt{m}}}$ and $B = \frac{\sqrt{m}}{1 - \sqrt{m}}$ into Eq. `(8)` and matching Eqs. `(A17)` and `(A20)` yields
     $$A = \frac{2\sqrt{2}}{3 m^{1/4} (1 - \sqrt{m}) \sqrt{1 + m + 6\sqrt{m}}}, \qquad \beta^2 A^2 = \frac{8}{81 \sqrt{m} (1 - \sqrt{m})^2 (1 + m + 6\sqrt{m})^2}.$$
     No pair $(A, \beta) \in \mathbb{R}^2$ satisfying the printed relation $\beta^2 A^2 = 9\sqrt{m}/(1 - \sqrt{m})^2$ solves Eq. `(8)`.
  2. By Eq. `(A23a)` ($\sqrt{m}\,\mathrm{sn}(y, m) = \mathrm{sn}(\sqrt{m}\,y, 1/m)$), for any real $\Delta \in \mathbb{R}$ and $0 < m < 1$, $|\mathrm{sn}(\sqrt{m}\,\Delta, 1/\sqrt{m})| = \sqrt{m}|\mathrm{sn}(\Delta, \sqrt{m})| \le \sqrt{m} < m^{1/4}$. Consequently, line 938 admits no real solution $\Delta \in \mathbb{R}$ and must instead be solved by the complex shift
     $$\Delta(m, s) = s\bigl(K(\sqrt{m}) + i v_0(m)\bigr) \in \mathbb{C} \setminus \mathbb{R}, \qquad v_0(m) = F\!\left(\arcsin\frac{1}{\sqrt{1 + \sqrt{m}}}, \sqrt{1 - m}\right) > 0,$$
     for $s \in \{1, -1\}$, under which the imaginary parts in $\mathrm{sn}(\beta x + \Delta, \sqrt{m}) - \mathrm{sn}(\beta x - \Delta, \sqrt{m})$ cancel identically and reproduce Eqs. `(A17)`–`(A22)`.
- **Formalization**: `Papers.arxiv_2507_19769.isPeriodicSmoothFieldEqSolution_periodicSolAVPos`, `Papers.arxiv_2507_19769.periodicAV_not_exists_real_delta`, `Papers.arxiv_2507_19769.periodicDeltaAV`, `Papers.arxiv_2507_19769.complexJacobiSnExt_periodicDeltaAV`, `Papers.arxiv_2507_19769.periodicComplexJacobiSn_sub_jacobiSn`, `Papers.arxiv_2507_19769.periodicSolAVPos_eq_sub_complexJacobiSn`, `Papers.arxiv_2507_19769.periodicSolAVNeg_eq_sub_complexJacobiSn`, and `Papers.arxiv_2507_19769.periodicSolAV_eqA18_counterexample` in [`Papers/arxiv_2507_19769/PeriodicSolitonsAV.lean`](Papers/arxiv_2507_19769/PeriodicSolitonsAV.lean) (building on [`Papers/arxiv_2507_19769/ComplexJacobi.lean`](Papers/arxiv_2507_19769/ComplexJacobi.lean)).

### 11. Minor Typographical Notes

- `asphi8.tex`, line 276: prints $\beta = \sqrt{{1}/3\sqrt{2}}$ instead of $\beta = 1/(3\sqrt{2})$ ($\beta^2 = 1/18$ in Eq. `(10)`, line 263).
- `asphi8.tex`, line 311: prints $+\delta(\delta - \frac{2c}{3b})$ inside the square-root denominator of Eq. `(16)` instead of $+\delta(\delta - \frac{2}{3})$ (as correctly printed in Eqs. `(17)` and `(18)` on lines 319 and 324).
- `asphi8.tex`, line 547: prints exponent $1/(2n + 1)$ in the local maximum formula $|\phi_+| = \left[\frac{|c| - \sqrt{c^2 - 4ab}}{2b}\right]^{1/(2n+1)}$ instead of $1/(2n - 1)$ (refuted by `Papers.arxiv_2507_19769.genPotential_line547_exponent_counterexample` in [`Papers/arxiv_2507_19769/GeneralizedPotential.lean`](Papers/arxiv_2507_19769/GeneralizedPotential.lean); compare Eq. `(2.2)`).
- `asphi8.tex`, line 864: prints $\beta = \sqrt{1/3(1 + m)}$ in Solution AIII instead of $\beta = 1/(3\sqrt{1 + m})$ (consistent with Eq. `(A2)` cited on line 849 and $\beta^2 = 1/(9(1 + m))$; refuted at $m = 1/2$ by `Papers.arxiv_2507_19769.periodicSolAIII_line864_counterexample` in [`Papers/arxiv_2507_19769/PeriodicSolitons.lean`](Papers/arxiv_2507_19769/PeriodicSolitons.lean)).
- `asphi8.tex`, line 911: omits the closing parenthesis in $\beta^2 = \frac{1}{9(1 + m + 6\sqrt{m}}$.
