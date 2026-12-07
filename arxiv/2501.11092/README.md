# On Gegenbauer Polynomials and Wronskian Determinants of Trigonometric Functions (`arXiv:2501.11092v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Minjian Yuan, *On Gegenbauer polynomials and Wronskian determinants of trigonometric functions* (`arXiv:2501.11092v1`, DOI: `10.1080/10652469.2026.2620429`).

## Formalization Notes

All references below are to the compiled LaTeX source `Wronskian_Determinant.tex` (`arXiv:2501.11092v1`). Each entry documents a mathematical discrepancy in the source display, cites a compiling Lean counterexample inside `namespace Papers.arxiv_2501_11092`, and records the amended theorem proved in the formalization.

### 1. Missing First Derivatives in Proposition 1 Display

- **Source location**: `Wronskian_Determinant.tex`, Section 2, Proposition 1 (lines 130–136).
- **Compiled text**: States
  $$\operatorname{Wr}\{f, fg_1, \dots, fg_{n-1}\} = f^n \operatorname{Wr}\{g_1, \dots, g_{n-1}\},$$
  omitting the first derivatives $g_1', \dots, g_{n-1}'$ that appear in Eq. (4) immediately below (lines 138–140).
- **Counterexample**: `Papers.arxiv_2501_11092.prop1_unprimed_counterexample` (`Papers/arxiv_2501_11092/Defs.lean`), taking smooth functions $f(t) = e^t$ and $g_1(t) = t$ at $t = 0$, where $\operatorname{Wr}\{e^t, t e^t\}(0) = 1 \ne 0 = e^0 \operatorname{Wr}\{t\}(0)$.
- **Amended formalization**: `Papers.arxiv_2501_11092.analyticWronskian_cons_mul` and `Papers.arxiv_2501_11092.det_jetCol_cons_mul` (`Papers/arxiv_2501_11092/Defs.lean`), proving
  $$\operatorname{Wr}\{f, fg_1, \dots, fg_m\} = f^{m+1} \operatorname{Wr}\{g_1', \dots, g_m'\}.$$

### 2. Missing $\pi^{n - 1}$ Factor in Eq. (23)

- **Source location**: `Wronskian_Determinant.tex`, Section 3, Eq. (23) (lines 456–460).
- **Compiled text**: Writes
  $$g_k^{(n-1)}(x) = \frac{\operatorname{Wr}\{\sin(\pi x), \dots, \sin((n - 1)\pi x), \sin((n + k)\pi x)\}}{\operatorname{Wr}\{\sin(\pi x), \dots, \sin((n - 1)\pi x)\}} = \frac{W_n^k(\pi x)}{W_{n-1}^0(\pi x)}.$$
  By the chain rule, differentiating $\sin(m\pi x)$ $r$ times with respect to $x$ brings out $\pi^r$, yielding $\pi^{n(n-1)/2} W_n^{(k)}(\pi x)$ in the numerator and $\pi^{(n-1)(n-2)/2} W_{n-1}^{(0)}(\pi x)$ in the denominator, whose ratio carries a factor of $\pi^{n - 1}$ relative to $W_n^{(k)}(\pi x) / W_{n-1}^{(0)}(\pi x)$.
- **Counterexample**: `Papers.arxiv_2501_11092.eqn_g_unscaled_counterexample` (`Papers/arxiv_2501_11092/DarbouxProof.lean`), showing at $n = 2$, $k = 0$, $x = 1 / 4$ that $g_0^{(1)}(1 / 4) \ne W_2^{(0)}(\pi / 4) / W_1^{(0)}(\pi / 4)$.
- **Amended formalization**: `Papers.arxiv_2501_11092.crumSineEigenfun_eq_pi_pow_mul_div` (`Papers/arxiv_2501_11092/DarbouxProof.lean`), proving
  $$g_k^{(n-1)}(x) = \pi^{n-1} \frac{W_n^{(k)}(\pi x)}{W_{n-1}^{(0)}(\pi x)} \qquad (n \ge 1,\; x \in (0, 1)).$$

### 3. Extraneous $\pi^{n(n-1)/2}$ Factor in the Final Section 3 Display

- **Source location**: `Wronskian_Determinant.tex`, Section 3, unnumbered final display (lines 510–513).
- **Compiled text**: Concludes
  $$W_n^{(k)}(\pi x) = W_{n-1}^0(\pi x) g_k^{(n-1)}(\pi x) = \pm (-2)^{\frac{n(n-1)}{2}} \pi^{\frac{n(n-1)}{2}} G(n + 1) \sin^{\frac{n(n+1)}{2}}(\pi x) C_k^{(n)}(\cos(\pi x)),$$
  with an extraneous factor $\pi^{n(n-1)/2}$ (arising from carrying $C = \pm \pi^{n-1}$ without dividing by $\pi^{n-1}$ from the repaired Eq. (23)) and an argument typo $g_k^{(n-1)}(\pi x)$ instead of $g_k^{(n-1)}(x)$.
- **Counterexample**: `Papers.arxiv_2501_11092.darboux_final_pi_power_counterexample` (`Papers/arxiv_2501_11092/DarbouxProof.lean`), showing at $n = 2$, $k = 0$, $x = 1 / 4$ that $W_2^{(0)}(\pi / 4) \ne \pm \pi^{2 \cdot 1 / 2} \widetilde{W}_2^{(0)}(\pi / 4)$.
- **Amended formalization**: `Papers.arxiv_2501_11092.trigWronskian_eq_pm_tilde` (`Papers/arxiv_2501_11092/DarbouxProof.lean`), proving $W_n^{(k)}(x) = \varepsilon \widetilde{W}_n^{(k)}(x)$ for a constant sign $\varepsilon \in \{1, -1\}$ and all $x \in \mathbb{R}$, matching Theorem 1 (`Papers.arxiv_2501_11092.trigWronskian_eq`).

## Source & Attribution

- **Title**: *On Gegenbauer polynomials and Wronskian determinants of trigonometric functions*
- **Author(s)**: Minjian Yuan
- **Copyright**: Copyright © 2025 Minjian Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11092v1 (`arXiv:2501.11092v1`); DOI: https://doi.org/10.1080/10652469.2026.2620429; arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and remarks in `Wronskian_Determinant.tex` are formalized and proved in `namespace Papers.arxiv_2501_11092` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Two independent proofs of Theorem 1 are formalized:
1. A direct inductive proof via recurrence relations (`Papers/arxiv_2501_11092/RecurrenceProof.lean`, proving the exact sign and closed form).
2. An independent Darboux–Crum spectral proof up to a global constant sign $\varepsilon \in \{1, -1\}$ (`Papers/arxiv_2501_11092/DarbouxProof.lean`), using the Sturm–Liouville eigenbasis of $\mathcal{L}_\mu$ on $L^2((0, 1))$ (`Papers/arxiv_2501_11092/SpectralEigenbasis.lean`) and Proposition 3's norm recursion (`Papers/arxiv_2501_11092/DarbouxTheory.lean`).

Three formula discrepancies in the compiled source are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| [Papers/arxiv_2501_11092.lean](Papers/arxiv_2501_11092/) | Public umbrella exporting all paper modules | — |
| [Papers/arxiv_2501_11092/Defs.lean](Papers/arxiv_2501_11092/Defs.lean) | Larsen's $k = 0$ formula, $W_n^{(k)}$, jet columns $\mathbf{V}_n$, Proposition 1 (repaired + counterexample), Chebyshev column reductions, $\widetilde{W}_n^{(k)}$ | `Wronskian_Determinant.tex`: Section 1 (Eq. (1)); Section 2 (Eq. (3), Proposition 1, Eq. (4), Eq. (6), Eq. (8), Eq. (10)) |
| [Papers/arxiv_2501_11092/DarbouxTheory.lean](Papers/arxiv_2501_11092/DarbouxTheory.lean) | Half-Schrödinger operator $\frac{1}{2}\partial_x^2 - c(x)$, Darboux factorization & intertwining, Crum's theorem (Theorem 2), Proposition 3, Lagrange–Green symmetry | `Wronskian_Determinant.tex`: Section 3 (Eq. (19), Eq. (20), Theorem 2 / Eqs. (21)–(22), Proposition 3 / Eq. (26)) |
| [Papers/arxiv_2501_11092/RecurrenceProof.lean](Papers/arxiv_2501_11092/RecurrenceProof.lean) | Lemmas 1–3 and direct inductive proof of Theorem 1 | `Wronskian_Determinant.tex`: Section 1 (Theorem 1 / Eq. (2)); Section 2 (Lemma 1 / Eq. (5), Lemma 2 / Eq. (9), Lemma 3 / Eqs. (11)–(12)) |
| [Papers/arxiv_2501_11092/SpectralEigenbasis.lean](Papers/arxiv_2501_11092/SpectralEigenbasis.lean) | Operator $\mathcal{L}_\mu$, spectral index $\nu$, Proposition 2 (eigenvalues, orthogonality, norms, complete Hilbert basis of $L^2((0, 1))$), Remark 1 (pointwise summability of $p_t(x, y)$) | `Wronskian_Determinant.tex`: Section 3 (Eq. (13), Proposition 2 / Eqs. (16)–(17), Remark 1 / Eq. (18)) |
| [Papers/arxiv_2501_11092/DarbouxProof.lean](Papers/arxiv_2501_11092/DarbouxProof.lean) | Crum sine seeds $g_k^{(m)}$, repaired Eq. (23), proportionality $g_k^{(n-1)} = C f_k^{(\mu_n)}$, Proposition 3 norm recursion, $C = \pm \pi^{n-1}$, up-to-sign Theorem 1 + counterexamples | `Wronskian_Determinant.tex`: Section 3 (Eq. (23), Eq. (24), Eq. (25), Eq. (27), unnumbered final display) |

## Upstream Reuse

The formalization reuses shared carriers and classical theorems from `Mathlib` and `PaperLib`:
- `PaperLib.Analysis.ODE.CrumDarboux`: `ODE.analyticWronskian`, `ODE.analyticWronskianMatrix`, `ODE.schrodingerOp`, `ODE.darbouxTransform`, `ODE.crumTransform`, `ODE.schrodingerOp_darbouxTransform`, `ODE.schrodingerOp_crumTransform`, and Sylvester–Jacobi Wronskian identities.
- `PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical`: `Polynomial.gegenbauerPoly`, its ODE, recurrence relations, `L^2` orthogonality and squared norms on $(0, \pi)$ against $\sin^{2\lambda}\theta$, and monomial expansion.
- `PaperLib.Analysis.SpecialFunctions.BarnesG`: `Real.barnesG` and its factorial/superfactorial identities.
- `Mathlib.Analysis.InnerProductSpace.l2Space` and `Mathlib.MeasureTheory.Function.L2Space`: `HilbertBasis`, `MeasureTheory.Lp ℝ 2`, and Stone–Weierstrass density.
