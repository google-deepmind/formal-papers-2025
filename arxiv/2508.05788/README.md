# There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Paulo M. Carvalho-Neto and Cesar E. T. Ledesma, *"There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions"*, `arXiv:2508.05788v1` (7 August 2025).

## Formalization Notes

A minor parenthetical remark in Proposition 1 (`Arxiv.tex`, line 121, writing $E_{\alpha, \alpha}(0) = 1$ in place of $E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1}$) does not affect any proof or main theorem in the paper; see [Formalization Notes](#formalization-notes) for the exact source citation, concrete counterexample (`Papers.arxiv_2508_05788.mittagLeffler_half_half_zero_ne_one` and `Papers.arxiv_2508_05788.not_forall_mittagLeffler_self_zero_eq_one`), and amended statements.

This document records statement discrepancies encountered while formalizing Paulo M. Carvalho-Neto and Cesar E. T. Ledesma, *"There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions"*, `arXiv:2508.05788v1` (7 August 2025, <https://arxiv.org/abs/2508.05788>).

---

### 1. Parenthetical Origin Value $E_{\alpha, \alpha}(0) = 1$ in Proposition 1

- **Source location**: `Arxiv.tex` (`arXiv:2508.05788v1`), Section 2, Proposition 1, lines 114–122 (specifically line 121).
- **Source statement**: After stating that for $\alpha > 0$ and every $t > 0$,
  $$
  \frac{\mathrm{d}}{\mathrm{d}t}\Big(E_\alpha(\lambda t^\alpha)\Big) = t^{\alpha - 1} \lambda E_{\alpha, \alpha}(\lambda t^\alpha),
  $$
  Proposition 1 remarks parenthetically:
  > *"Here, $E_{\alpha,\alpha}(z)$ denotes one of the two-parameter Mittag–Leffler functions, which are also analytic and share similar properties, such as $E_{\alpha,\alpha}(0) = 1$ and $E_{\alpha,\alpha}(t) > 0$ for every $t \geq 0$. For more details on this function, see [3, Chapter 4]."*
- **Note**: Under the standard two-parameter Mittag-Leffler series definition (as in R. Gorenflo, A. A. Kilbas, F. Mainardi, and S. V. Rogosin, *Mittag-Leffler Functions, Related Topics and Applications*, Springer, 2014, Chapter 4, eq. (4.1.1))
  $$
  E_{\alpha, \beta}(z) = \sum_{n=0}^\infty \frac{z^n}{\Gamma(\alpha n + \beta)}, \qquad \alpha > 0,
  $$
  evaluating at $z = 0$ leaves only the $n = 0$ term:
  $$
  E_{\alpha, \alpha}(0) = \frac{1}{\Gamma(\alpha)}.
  $$
  While the one-parameter Mittag-Leffler function $E_\alpha(z) = E_{\alpha, 1}(z)$ satisfies $E_\alpha(0) = \Gamma(1)^{-1} = 1$ for every $\alpha > 0$, the diagonal two-parameter function satisfies $E_{\alpha, \alpha}(0) = 1$ if and only if $\Gamma(\alpha) = 1$ (for $\alpha > 0$, only at $\alpha = 1$ and $\alpha = 2$). In particular, throughout the fractional regime $\alpha \in (0, 1)$ studied in Theorem 4, strict convexity and the pole at $0$ give $\Gamma(\alpha) > 1$, so $0 < E_{\alpha, \alpha}(0) < 1$.
- **Lean counterexample on genuine carriers**: In `Papers/arxiv_2508_05788/SemigroupAbsence.lean`, `Papers.arxiv_2508_05788.mittagLeffler_half_half_zero_ne_one` and `Papers.arxiv_2508_05788.not_forall_mittagLeffler_self_zero_eq_one` prove under standard Lean axioms for $\alpha = \frac{1}{2} > 0$ (which satisfies the hypothesis $\alpha > 0$ of Proposition 1 as well as $\alpha \in (0, 1)$ of Theorem 4) that
  $$
  E_{1/2, 1/2}(0) = \frac{1}{\Gamma(1 / 2)} = \frac{1}{\sqrt{\pi}} \neq 1:
  $$
  ```lean
  theorem Papers.arxiv_2508_05788.mittagLeffler_half_half_zero_ne_one :
      Real.mittagLeffler (1 / 2) (1 / 2) 0 ≠ 1

  theorem Papers.arxiv_2508_05788.not_forall_mittagLeffler_self_zero_eq_one :
      ¬ ∀ α : ℝ, 0 < α → Real.mittagLeffler α α 0 = 1
  ```
- **Amended statements and downstream impact**:
  - The exact value $E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1}$ is formalized in `Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_inv_gamma` (from `Real.mittagLeffler_zero` in `PaperLib/Analysis/SpecialFunctions/MittagLeffler.lean`).
  - The sharp characterization $E_{\alpha, \alpha}(0) = 1 \iff \Gamma(\alpha) = 1$ is proved in `Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_one_iff`.
  - Strict positivity at the origin $E_{\alpha, \alpha}(0) > 0$ for all $\alpha > 0$ is proved in `Papers.arxiv_2508_05788.mittagLeffler_self_zero_pos`, and positivity $E_{\alpha, \alpha}(t) > 0$ for all $t \ge 0$ and $\alpha > 0$ is proved in `Papers.arxiv_2508_05788.mittagLeffler_self_pos` (from `Real.mittagLeffler_pos`).
  - **Zero impact on main results**: In the proof of Theorem 4 (`\label{202508041619}`, `Arxiv.tex`, lines 204–207), passing to the limit as $t \to 0^+$ in $\lambda = t^{1 - \alpha} \omega \mathrm{e}^{\omega t} / E_{\alpha, \alpha}(\lambda t^\alpha)$ requires only that the denominator $E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1}$ be nonzero (which holds by `Papers.arxiv_2508_05788.mittagLeffler_self_zero_pos`). Consequently, Theorem 4 (`Papers.arxiv_2508_05788.mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo`), Corollary 5 (`Papers.arxiv_2508_05788.mittagLefflerOne_mul_rpow_add_eq_mul_iff`), and the Section 3 matrix Corollary (`Papers.arxiv_2508_05788.mittagLefflerOne_smul_rpow_add_eq_mul_iff`) hold without any modification to their hypotheses or conclusions.

## Source & Attribution

- **Title**: *There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions*
- **Authors**: Paulo M. Carvalho-Neto (Department of Mathematics, Federal University of Santa Catarina, Florianópolis, Brazil) and Cesar E. T. Ledesma (Department of Mathematics, National University of Trujillo, La Libertad, Peru)
- **Copyright**: Copyright © 2025 Paulo M. Carvalho-Neto and Cesar E. T. Ledesma, retained under the license below.
- **Source**: <https://arxiv.org/abs/2508.05788> (exact formalized version: `arXiv:2508.05788v1`, submitted 7 August 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0` (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work is provided as-is and as-available, without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2508_05788.lean`, `Papers/arxiv_2508_05788/SemigroupAbsence.lean`, and `Papers/arxiv_2508_05788/MatrixExtension.lean`) and companion documentation (`Papers/arxiv_2508_05788/README.md`) constitute an AI-generated formalization adapted from `arXiv:2508.05788v1`, translating and formalizing the mathematical definitions, statements, and proofs of the preprint in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete formalization of all compiled mathematical content in Sections 1–3 of `arXiv:2508.05788v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper declarations isolated inside `namespace Papers.arxiv_2508_05788`.

The paper resolves a foundational question in fractional dynamics: although $u(t) = E_\alpha(\lambda t^\alpha) u_0$ solves the linear Caputo fractional initial value problem ${}^c D_t^\alpha u(t) = \lambda u(t)$ for $\alpha \in (0, 1)$, when does the kernel $t \mapsto E_\alpha(\lambda t^\alpha)$ satisfy the semigroup (concatenation) functional equation
$$
E_\alpha\big(\lambda (t + s)^\alpha\big) = E_\alpha(\lambda t^\alpha)\, E_\alpha(\lambda s^\alpha) \qquad \text{for all } t, s \in [0, \infty)\text{?}
$$
Carvalho-Neto and Ledesma prove analytically—without relying on heuristic Laplace-transform manipulations—that for $\alpha \in (0, 1]$ and $\lambda \in \mathbb{R}$, concatenation holds on $[0, \infty)$ if and only if either $\alpha = 1$ (the classical exponential $E_1(\lambda t) = \mathrm{e}^{\lambda t}$) or $\lambda = 0$, and extend this criterion to similarity-diagonalizable real $n \times n$ matrices $E_\alpha(t^\alpha A)$.

### Proof Architecture

1. **Power-kernel derivative (`Proposition 1`)**: For $\alpha > 0$, $\lambda \in \mathbb{R}$, and $t > 0$, term-by-term differentiation of the entire Mittag-Leffler series yields
   $$
   \frac{\mathrm{d}}{\mathrm{d}t}\Big(E_\alpha(\lambda t^\alpha)\Big) = t^{\alpha - 1} \lambda E_{\alpha, \alpha}(\lambda t^\alpha),
   $$
   with $E_{\alpha, \alpha}(z)$ entire on $\mathbb{C}$, $E_{\alpha, \alpha}(t) > 0$ for every $t \ge 0$, and $E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1} > 0$.
2. **Half-line to full-line Cauchy exponential extension (`Theorem 2` and `Lemma 3`)**: Given any continuous strictly positive function $f : [0, \infty) \to \mathbb{R}$ satisfying $f(t + s) = f(t) f(s)$ for $t, s \ge 0$, the shifted family $\psi_n(\tau) = f(\tau + n) / f(n)$ on $[-n, \infty)$ forms a coherent system of continuous extensions that glue to a global continuous multiplicative map $F : \mathbb{R} \to \mathbb{R}$ with $F(0) = 1$, forcing $F(\tau) = \mathrm{e}^{\omega \tau}$ for some $\omega \in \mathbb{R}$. In the formalization of `Theorem 4`, strict positivity of $f(t) = E_\alpha(\lambda t^\alpha)$ on $[0, \infty)$ is deduced directly for *all* $\lambda \in \mathbb{R}$ from continuity at $0$, $f(0) = 1$, and multiplicativity: writing $\tau = k u$ with $k \in \mathbb{N}$ large enough that $f(u) > 1 / 2$ yields $f(\tau) = f(u)^k > 0$.
3. **Asymptotic blow-up at $t \to 0^+$ (`Theorem 4` and `Corollary 5`)**: Equating derivatives of $E_\alpha(\lambda t^\alpha) = \mathrm{e}^{\omega t}$ on $(0, \infty)$ yields $\lambda E_{\alpha, \alpha}(\lambda t^\alpha) = t^{1 - \alpha} \omega \mathrm{e}^{\omega t}$. For $\alpha \in (0, 1)$, we have $1 - \alpha > 0$, so letting $t \to 0^+$ gives $\lambda E_{\alpha, \alpha}(0) = 0$ and hence $\lambda = 0$.
4. **Spectral reduction for diagonalizable real matrices (`Section 3 Corollary`)**: Using matrix Mittag-Leffler similarity equivariance $E_\alpha(t^\alpha A) = P \, \mathrm{diag}\big(E_\alpha(d_i t^\alpha)\big) P^{-1}$ when $P^{-1} A P = \mathrm{diag}(d)$, matrix concatenation decouples into $n$ scalar functional equations for the eigenvalues $d_i$, forcing $d_i = 0$ for all $i$ (hence $A = 0$) whenever $\alpha \in (0, 1)$.

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2508_05788` (abbreviated `P.` in the table below).

| Paper section & item (`arXiv:2508.05788v1`) | Lean module | Primary declarations |
|:--- |:--- |:--- |
| **Section 1**: Series definition of $E_\alpha(z)$ and classical specialization $E_1(z) = \mathrm{e}^z$ (`Arxiv.tex`, lines 76–80) | `Papers/arxiv_2508_05788/SemigroupAbsence.lean` (via `PaperLib/Analysis/SpecialFunctions/MittagLeffler.lean`) | `P.mittagLefflerOne_eq_tsum`, `P.hasSum_mittagLefflerOne`, `P.mittagLefflerOne_one_complex`, `P.mittagLefflerOne_one_real` |
| **Section 2, Proposition 1** (`\label{202508041600}`, lines 114–122): $\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(\lambda t^\alpha) = t^{\alpha - 1} \lambda E_{\alpha, \alpha}(\lambda t^\alpha)$ and analyticity/positivity of $E_{\alpha, \alpha}$ | `Papers/arxiv_2508_05788/SemigroupAbsence.lean` | `P.hasDerivAt_mittagLefflerOne_rpow_mul`, `P.deriv_mittagLefflerOne_rpow_mul`, `P.analyticOnNhd_mittagLeffler_self`, `P.mittagLeffler_self_pos`, `P.mittagLeffler_self_zero_pos`, `P.mittagLeffler_self_zero_eq_inv_gamma`, `P.mittagLeffler_self_zero_eq_one_iff`, `P.mittagLeffler_half_half_zero_ne_one`, `P.not_forall_mittagLeffler_self_zero_eq_one` |
| **Section 2, Theorem 2** (`\label{202508041539}`, lines 126–135): Aczél characterization of continuous multiplicative $f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 1$ | `Papers/arxiv_2508_05788/SemigroupAbsence.lean` (via `PaperLib/Analysis/FunctionalEquation/ExponentialCauchy.lean`) | `P.exists_eq_exp_mul_of_continuous_of_map_add` |
| **Section 2, Lemma 3 & global extension** (`\label{202508041515}`, lines 139–163, 183–195): Shifted extensions $\psi_n(\tau) = f(\tau + n) / f(n)$ on $[-n, \infty)$ and global continuous multiplicative extension $F : \mathbb{R} \to \mathbb{R}$ | `Papers/arxiv_2508_05788/SemigroupAbsence.lean` | `P.halfLineShiftExt`, `P.halfLineShiftExt_def`, `P.halfLineShiftExt_apply`, `P.continuousOn_halfLineShiftExt`, `P.halfLineShiftExt_eqOn_Ici_zero`, `P.halfLineShiftExt_eqOn_of_lt`, `P.halfLineShiftExt_eqOn_of_le`, `P.halfLineShiftExt_continuousOn_and_eqOn`, `P.halfLineGlobalExt`, `P.halfLineGlobalExt_def`, `P.halfLineGlobalExt_eq_halfLineShiftExt`, `P.halfLineGlobalExt_eqOn_Ici_zero`, `P.continuous_halfLineGlobalExt`, `P.halfLineGlobalExt_zero`, `P.halfLineGlobalExt_add` |
| **Section 2, Theorem 4** (`\label{202508041619}`, lines 167–208): For $\alpha \in (0, 1)$ and $\lambda \in \mathbb{R}$, $E_\alpha(\lambda (t + s)^\alpha) = E_\alpha(\lambda t^\alpha) E_\alpha(\lambda s^\alpha)$ on $[0, \infty)$ iff $\lambda = 0$ | `Papers/arxiv_2508_05788/SemigroupAbsence.lean` | `P.mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo` |
| **Section 2, Corollary 5** (`\label{202508041638}`, lines 212–224): For $\alpha \in (0, 1]$ and $\lambda \in \mathbb{R}$, concatenation holds on $[0, \infty)$ iff $\alpha = 1$ or $\lambda = 0$ | `Papers/arxiv_2508_05788/SemigroupAbsence.lean` | `P.mittagLefflerOne_mul_rpow_add_eq_mul_iff`, `P.not_forall_mittagLefflerOne_half_neg_one_rpow_add_eq_mul`, `P.not_forall_mittagLefflerOne_half_one_rpow_add_eq_mul`, `P.mittagLefflerOne_one_neg_one_rpow_add_eq_mul`, `P.exp_neg_halfLineShiftExt_witness` |
| **Section 3, Matrix spectral representation & Corollary** (`Arxiv.tex`, lines 254–268): Matrix Mittag-Leffler series $E_\alpha(t^\alpha A)$, diagonalizable basis representation, and concatenation criterion $\alpha = 1 \lor A = 0$ for diagonalizable $A \in M_n(\mathbb{R})$ | `Papers/arxiv_2508_05788/MatrixExtension.lean` (via `PaperLib/Analysis/BanachAlgebra/MittagLeffler.lean` and `PaperLib/LinearAlgebra/Diagonalizable/Basic.lean`) | `P.mittagLefflerOne_smul_rpow_eq_conj_diagonal`, `P.mittagLefflerOne_smul_rpow_add_eq_mul_of_eq_one_or_eq_zero`, `P.mittagLefflerOne_smul_rpow_add_eq_mul_iff_of_isDiagonalizable`, `P.mittagLefflerOne_smul_rpow_add_eq_mul_iff`, `P.coupledDissipative_fin_two_mittagLefflerOne_witness`, `P.ones_fin_two_mittagLefflerOne_witness` |
| **Umbrella export** | `Papers/arxiv_2508_05788.lean` | Re-exports `SemigroupAbsence` and `MatrixExtension` |

## Concrete Non-Vacuity & Sharpness Witnesses

- **Half-line / full-line functional equation & scalar Mittag-Leffler witnesses** (`Papers/arxiv_2508_05788/SemigroupAbsence.lean`):
  - `Papers.arxiv_2508_05788.exp_neg_halfLineShiftExt_witness`: non-constant continuous strictly positive multiplicative witness $t \mapsto \mathrm{e}^{-t}$ satisfying all hypotheses of Lemma 3 and Theorem 2 simultaneously.
  - `Papers.arxiv_2508_05788.not_forall_mittagLefflerOne_half_neg_one_rpow_add_eq_mul` and `Papers.arxiv_2508_05788.not_forall_mittagLefflerOne_half_one_rpow_add_eq_mul`: explicit disproofs of concatenation on $[0, \infty)$ at $\alpha = 1 / 2$ for both dissipative ($\lambda = -1$) and growing ($\lambda = 1$) rates.
  - `Papers.arxiv_2508_05788.mittagLefflerOne_one_neg_one_rpow_add_eq_mul`: classical concatenation at $\alpha = 1$, $\lambda = -1$.
- **Coupled non-diagonal $2 \times 2$ real matrix witnesses** (`Papers/arxiv_2508_05788/MatrixExtension.lean`):
  - `Papers.arxiv_2508_05788.coupledDissipative_fin_two_mittagLefflerOne_witness`: verifies on the non-diagonal invertible real symmetric matrix $A = \begin{pmatrix} -2 & 1 \\ 1 & -2 \end{pmatrix}$ (eigenvalues $-1$ and $-3$) that all hypotheses of the Section 3 Corollary hold jointly, concatenation fails at $\alpha = 1 / 2$, and concatenation holds at $\alpha = 1$.
  - `Papers.arxiv_2508_05788.ones_fin_two_mittagLefflerOne_witness`: verifies on the singular rank-$1$ non-diagonal real symmetric matrix $M = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ (eigenvalues $2$ and $0$) that a single nonzero eigenvalue already destroys fractional concatenation at $\alpha = 1 / 2$.

## Building & Verifying

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
