# Notes on Number of One-Troughed Travelling Waves in Asymmetrically Supported Bending Beam

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, `sorry`-free) of Hana Formánková Levá and Gabriela Holubová, *Notes on number of one-troughed travelling waves in asymmetrically supported bending beam* (`arXiv:2501.07940v1`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered when formalizing Hana Formánková Levá and Gabriela Holubová, *Notes on number of one-troughed travelling waves in asymmetrically supported bending beam*, `arXiv:2501.07940v1` (`manuscript_FL_H_arXiv.tex`).

---

### 1. Section 4 (`manuscript_FL_H_arXiv.tex`, line 467): Displayed $p \to 0^+$ Limit Formula for $L(c, p, \theta)$

#### Compiled source statement (`arXiv:2501.07940v1`)

In the introductory paragraph of Section 4 (`manuscript_FL_H_arXiv.tex`, lines 466–468), the paper displays the $p \to 0$ limit of the counting function $L(c, p, \theta)$ at a fixed slope $\theta$ as

$$\lim_{p \to 0} L(c, p, \theta) = \frac{1}{\pi}\arctan\!\left(\frac{c(c^2 - 1)\theta - c\sqrt{2 - c^2}}{c^2 - 1 + c^2\theta\sqrt{2 - c^2}}\right) - \frac{c}{\pi}\!\left(\sqrt{2 - c^2} + \theta_{\min}(c)\right) =: \tilde{L}(c, \theta).$$

#### Note

Evaluating $\lim_{p \to 0^+} L(c, p, \theta) = \lim_{p \to 0^+} (L_1(c, p c^4 / 4, \theta) + L_2(c, p c^4 / 4, \theta))$ for fixed $c \in (0, \sqrt{2})$ and $\theta < -\sqrt{2 - c^2}$ (away from the vertical asymptotes $A := c^2 - 1 + c^2\theta\sqrt{2 - c^2} = 0$ and $B := c(\sqrt{2 - c^2} + \theta(1 - c^2)) = 0$) gives two corrections:

1. **Free slope $\theta$ vs. $\theta_{\min}(c)$ in the linear tail term**: Since $\kappa_1 \sim \frac{c}{2}\sqrt{p}$, $\kappa_2 \to c$, and $\kappa_1^2 / \xi \to 1 / c^2$ as $p \to 0^+$, the second summand satisfies
   $$\lim_{p \to 0^+} L_2(c, p c^4 / 4, \theta) = -\frac{c}{\pi}\!\left(\sqrt{2 - c^2} + \theta\right),$$
   which depends on the evaluation slope $\theta$ rather than the constant $\theta_{\min}(c)$ (line 492 of `manuscript_FL_H_arXiv.tex` correctly writes $\theta_{\min}^+$ when evaluating specifically at $\theta = \theta_{\min}^+$, whereas line 467 retains $\theta_{\min}(c)$ for general $\theta$).
2. **Branch shift of $\arctan$**: As $p \to 0^+$, the argument of $\arctan$ in $L_1$ approaches $A / B$, so using $\arctan(A / B) + \arctan(B / A) = \operatorname{sgn}(A/B)\frac{\pi}{2}$ yields
   $$\lim_{p \to 0^+} L_1(c, p c^4 / 4, \theta) = \frac{1}{2} + \frac{1}{\pi}\arctan\!\left(\frac{A}{B}\right) = \mathbf{1}_{A / B > 0} + \frac{1}{\pi}\arctan\!\left(\frac{c(c^2 - 1)\theta - c\sqrt{2 - c^2}}{c^2 - 1 + c^2\theta\sqrt{2 - c^2}}\right),$$
   so an additional $+1$ branch term appears whenever $A / B > 0$.

#### Counterexample and amended statement

- **Counterexample (`Papers/arxiv_2501_07940/MaxBound.lean`)**:
  - `Papers.arxiv_2501_07940.paper_p_zero_limit_disproof` evaluates at $c = 1 \in (0, \sqrt{2})$ and $\theta = -2 < -\sqrt{2 - 1^2} = -1$, proving that
    $$\lim_{p \to 0^+} L(1, p, -2) = \frac{1}{\pi}\arctan\!\left(\frac{1}{2}\right) + \frac{1}{\pi} < \frac{1}{\pi}\arctan\!\left(\frac{1}{2}\right) - \frac{1 + \theta_{\min}(1)}{\pi}$$
    since $\theta_{\min}(1) < -2$.
- **Amended statement (`Papers/arxiv_2501_07940/MaxBound.lean`)**:
  - `Papers.arxiv_2501_07940.tendsto_Lfun_zero` proves the exact right-hand limit along $\mathcal{N}_{>}(0)$ for all $0 < c$, $c^2 < 2$, and $\theta < -\sqrt{2 - c^2}$ with $A \ne 0$ and $B \ne 0$:
    $$\lim_{p \to 0^+} L(c, p, \theta) = \mathbf{1}_{A / B > 0} + \frac{1}{\pi}\arctan\!\left(\frac{c(c^2 - 1)\theta - c\sqrt{2 - c^2}}{c^2 - 1 + c^2\theta\sqrt{2 - c^2}}\right) - \frac{c}{\pi}\!\left(\sqrt{2 - c^2} + \theta\right).$$

---

### 2. Minor Formalization Notes

- **Boundary case $p = p_0(c)$ in Section 3 (`manuscript_FL_H_arXiv.tex`, lines 393–432)**: Lemmas `lemma:p>p0` and `lemma:p<p0` state strict inequalities $p > p_0(c)$ and $p < p_0(c)$, respectively. On the separating curve $p = p_0(c)$ ($c \in (1, \sqrt{2})$), the denominator coefficient $2 - c^2 - c^2\sqrt{1 - p}$ in $\theta_1(c, p)$ vanishes, so $L(c, p, \theta)$ is continuous on the entire interval $(-\infty, \theta_2(c, p))$ with $R(L) \subset (0, \frac{1}{2} + \frac{\kappa_2}{2\kappa_1})$ just as for $p < p_0(c)$. In `Papers/arxiv_2501_07940/MaxBound.lean`, `lemma_p_le_p0` proves the bound $\le \lceil (k + 1)/2 \rceil - 1$ uniformly for all $p \le p_0(c)$, and `lemma_p_lt_p0` specializes it to $p < p_0(c)$.

## Source & Attribution

- **Title**: *Notes on number of one-troughed travelling waves in asymmetrically supported bending beam*
- **Author(s)**: Hana Formánková Levá, Gabriela Holubová
- **Copyright**: Copyright © 2025 Hana Formánková Levá, Gabriela Holubová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07940 (`arXiv:2501.07940v1`); DOI: https://doi.org/10.21136/AM.2025.0035-25; Published (math.AP, DOI 10.21136/AM.2025.0035-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Classical fourth-order asymmetrically supported bending-beam PDE $u_{\tau\tau} + u_{xxxx} + a u^+ - b u^- = 1$ on $\mathbb{R} \times (0, \infty)$ with far-field boundary conditions $u(x, \tau) \to 1/a$ and $u_x(x, \tau) \to 0$ as $|x| \to +\infty$, travelling-wave reduction $a u(x, \tau) = 1 + z(a^{1/4} x - c \sqrt{a}\,\tau)$ with $\xi = b/a$, shift rigidity for even decaying one-troughed waves, fourth-order linear ODE Cauchy uniqueness and exact solution classification on the outer ($z \ge -1$) and inner ($z \le -1$) regimes, and $C^4$ gluing across the two crossing points $\{t_1, -t_1\}$ (Sections 1–2, [`BeamODE.lean`](Papers/arxiv_2501_07940/BeamODE.lean)).
  - Existence, uniqueness, bounds, trigonometric/angle reformulations ($\phi^*$), and exact tail-positivity characterization ($z_1(t) > -1$ for all $t < t_1 \iff \theta > \theta_{\min}(c)$) for the critical interface slope $\theta_{\min}(c)$ (Section 2, [`ThetaMin.lean`](Papers/arxiv_2501_07940/ThetaMin.lean)).
  - Counting function $L(c, \xi, \theta)$ and rescaled $L(c, p, \theta)$ ($p = 4\xi/c^4$), discontinuity curves $\theta_1(c, p)$ and $\theta_2(c, p)$, regime threshold $p_0(c) = 4(c^2 - 1)/c^4$, exact reduction from even one-troughed waves to integer level sets $L(c, p, \theta) = k$, Wronskian derivative formula showing $L'_\theta < 0$, and one-sided limits and range bounds on each continuity interval (Sections 2–3, [`LFunction.lean`](Papers/arxiv_2501_07940/LFunction.lean)).
  - Nonexistence when the admissible interval $(\theta_{\min}(c), \theta_2(c, p))$ is empty, strip threshold curves $p_k = 1 - ((k^2 - 1)/(k^2 + 1))^2$, regime-wise multiplicity bounds in Lemma `lemma:p>p0` ($\le 2(\lceil k/2 \rceil - 1)$), Corollary `lemma:0_sol` ($0$ waves for $p \in (16/25, 1)$ with $p > p_0$), and Lemma `lemma:p<p0` ($\le \lceil (k+1)/2 \rceil - 1$), uniform supremum bound $\sup_{\Omega(c)} L(c, p, \theta) \le L_s(c) < 7$ (Lemma `lemma:sup_L`), main theorem proving at most $6$ even one-troughed travelling waves for $c^2 \in (0, 2)$ and $b/a \in (0, c^4/4)$ at both the ODE and PDE levels (Theorem `th:max_number`), and the repaired $p \to 0^+$ limit formula with an explicit counterexample to the Section 4 limit expression (Sections 3–4, [`MaxBound.lean`](Papers/arxiv_2501_07940/MaxBound.lean)).
  - Rigorous verification of the two concrete multiplicity examples from Section 5: nonexistence ($0$ waves) at $(c, p) = (0.99, 0.4)$ ([`ExamplesZero.lean`](Papers/arxiv_2501_07940/ExamplesZero.lean)) and exact multiplicity $5$ (five distinct non-translate even one-troughed waves and PDE solutions) at $(c, p) = (0.61005, 0.00065)$ ([`ExamplesFive.lean`](Papers/arxiv_2501_07940/ExamplesFive.lean)).
- **Descriptive / non-theorem sections**: Numerical grid-colouring plots over $(0, \sqrt{2}) \times (0, 1)$ in Section 5 and open questions in Section 6 are descriptive discussion rather than theorem statements.

## Module Mapping

| Source Section (`manuscript_FL_H_arXiv.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1–§2 (`\label{sec:introduction}`, Eqs. `\eqref{eq:original_problem}`–`\eqref{eq:4}`) | Beam PDE/ODE equivalence, shift rigidity, characteristic roots, fourth-order linear ODE classification, and $C^4$ gluing | [`BeamODE.lean`](Papers/arxiv_2501_07940/BeamODE.lean) |
| §2 (`\label{sec:symmetric_one_troughed}`, Eqs. `\eqref{eq:first_theta_min}`–`\eqref{eq:cotg_theta_min}`) | Existence and uniqueness of $\theta_{\min}(c)$ and $t^*(c)$, tail positivity equivalence, and angle reformulation $\phi^*(c)$ | [`ThetaMin.lean`](Papers/arxiv_2501_07940/ThetaMin.lean) |
| §2–§3 | Counting function $L(c, \xi, \theta)$ and $L(c, p, \theta)$, discontinuity slopes $\theta_1, \theta_2$, curve $p_0(c)$, matching bijection, $L'_\theta < 0$, and branch limits | [`LFunction.lean`](Papers/arxiv_2501_07940/LFunction.lean) |
| §3–§4 | Strip multiplicity bounds, supremum bound $L_s(c) < 7$, main theorem of at most $6$ even one-troughed waves, and $p \to 0^+$ limit repair | [`MaxBound.lean`](Papers/arxiv_2501_07940/MaxBound.lean) |
| §5 | Intermediate-value root criteria, inner trough bounds, and zero-wave nonexistence at $(c, p) = (0.99, 0.4)$ | [`ExamplesZero.lean`](Papers/arxiv_2501_07940/ExamplesZero.lean) |
| §5 (`\label{sec:experiments}`, Fig. `\ref{fig:figures_sol}`) | Existence of $5$ distinct non-translate even one-troughed waves and PDE solutions at $(c, p) = (0.61005, 0.00065)$ | [`ExamplesFive.lean`](Papers/arxiv_2501_07940/ExamplesFive.lean) |
| Umbrella re-export | Re-exports all modules under `namespace Papers.arxiv_2501_07940` | [`Papers/arxiv_2501_07940.lean`](Papers/arxiv_2501_07940/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2501_07940'
lake exe axioms --module 'Papers.arxiv_2501_07940'
```
