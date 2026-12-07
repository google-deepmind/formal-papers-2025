# Formalization of *Several generalized Bohr-type inequalities with two parameters* (`arXiv:2502.02828`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled source `main.tex` of Wanqing Hou, Qihan Wang, and Boyong Long, *Several generalized Bohr-type inequalities with two parameters* (`arXiv:2502.02828`), together with Lean 4 counterexamples on genuine canonical carriers and sharp amended statements.

---

### 1. Sharpness of $R_N$ in Theorem 1.2 (Section 1, lines 108–113)

#### Compiled Source Statement

Theorem 1.2 (quoting Liu, Shang, and Xu, *J. Inequal. Appl.* 2018) states that for an integer $N \ge 2$ and an analytic function $f(z) = \sum_{k=N}^{\infty} a_k z^k$ on $\mathbb{D}$ with $|f(z)| < 1$,
$$|f(z)| + \sum_{k=N}^{\infty} \left|\frac{f^{(k)}(z)}{k!}\right| r^k \le 1 \quad \text{for } |z| = r \le R_N,$$
where $R_N$ is the minimum positive root of $(1 + r)(1 - 2r)(1 - r)^{N-1} - 2r^N = 0$, and states that *"The radius $R_N$ is the best possible."*

#### Note

While the inequality holds for all $|z| \le R_N$ (`Papers.arxiv_2502_02828.liuShangXu_bohr_le_one`), the radius $R_N$ is not sharp under the hypothesis $f(z) = \sum_{k=N}^{\infty} a_k z^k$ (i.e., $a_0 = \cdots = a_{N-1} = 0$). Under that vanishing hypothesis, the Schwarz lemma forces $|f(z)| \le r^N$, whereas $R_N$ is the sharp radius for the inequality $|f(z)| + \sum_{k=N}^{\infty} |f^{(k)}(z)/k!| r^k \le 1$ over general analytic self-maps $f(z) = \sum_{k=0}^{\infty} a_k z^k$ without the vanishing condition $a_0 = \cdots = a_{N-1} = 0$.

#### Lean Counterexample & Amended Formulation

- **Inequality on $|z| \le R_N$**: `Papers.arxiv_2502_02828.liuShangXu_bohr_le_one` (`Papers/arxiv_2502_02828/PriorBohr.lean`) establishes the inequality for all $N \ge 2$ and $|z| \le R_N$.
- **Counterexample to sharpness (`N = 2`, `r = 19 / 50`)**: `Papers.arxiv_2502_02828.not_liuShangXu_bohr_sharp_two` (`Papers/arxiv_2502_02828/PriorBohr.lean`) proves both $R_2 < 19/50$ and that for *every* holomorphic function $f : \mathbb{D} \to \mathbb{D}$ with $f(0) = f'(0) = 0$ and *every* $z \in \mathbb{D}$ with $|z| = 19/50$, the Schwarz bound $|f(z)| \le (19/50)^2 = 361/2500$ and the Dai–Pan derivative estimate yield
  $$|f(z)| + \sum_{k=2}^{\infty} \left|\frac{f^{(k)}(z)}{k!}\right| |z|^k \le \frac{361}{2500} + \frac{9025}{12834} = \frac{13597787}{16042500} < 1.$$

---

### 2. Boundary Strict Derivative Positivity in Lemma 2.3 (Section 2, lines 147–153)

#### Compiled Source Statement

Lemma 2.3 states: *"Let $p \in (0, 2]$, $A \in (0, p/2]$ and $x \in [0, 1)$. Then $\Phi'(x) > 0$ where $\Phi(x) = x^p + A(1 - x^2)$."*

#### Note

Strict positivity $\Phi'(x) > 0$ fails in two boundary regimes satisfying every hypothesis of Lemma 2.3:

1. **Constant boundary $(p, A) = (2, 1)$**: $\Phi(x) = x^2 + (1 - x^2) = 1$ identically, so $\Phi'(x) = 0$ for every $x \in [0, 1)$.
2. **Left endpoint $x = 0$ when $p \in (1, 2]$**: $\Phi$ is differentiable at $0$ with $\Phi'(0) = 0$, even when $p < 2$ and $A < p/2$.

#### Lean Counterexamples & Sharp Amended Statements

- **Counterexamples**:
  - `Papers.arxiv_2502_02828.deriv_phiAux_two_one_eq_zero` and `Papers.arxiv_2502_02828.not_deriv_phiAux_pos_boundary` (`Papers/arxiv_2502_02828/Lemmas.lean`) verify $\Phi'(x) = 0$ for all $x \in \mathbb{R}$ when $(p, A) = (2, 1)$.
  - `Papers.arxiv_2502_02828.deriv_phiAux_zero_eq_zero_of_one_lt` and `Papers.arxiv_2502_02828.not_deriv_phiAux_pos_at_zero` (`Papers/arxiv_2502_02828/Lemmas.lean`) verify $\Phi'(0) = 0$ for all $p > 1$ and $A \in \mathbb{R}$ (explicitly at $(p, A, x) = (3/2, 1/2, 0)$).
- **Amended statements**:
  - `Papers.arxiv_2502_02828.deriv_phiAux_pos` (`Papers/arxiv_2502_02828/Lemmas.lean`) proves $\Phi'(x) > 0$ for all $p \in (0, 2]$, $A \in (0, p/2]$ with $p < 2 \lor A < p/2$, and $x \in (0, 1)$.
  - `Papers.arxiv_2502_02828.monotoneOn_phiAux` and `Papers.arxiv_2502_02828.monotoneOn_phiAux_of_nonneg` (`Papers/arxiv_2502_02828/Lemmas.lean`) prove that $\Phi$ is monotone nondecreasing on $[0, 1]$ for all $p \in (0, 2]$ and $A \in [0, p/2]$, which provides the exact monotonicity property used in Section 3.

## Source & Attribution

- **Title**: *Several generalized Bohr-type inequalities with two parameters*
- **Author(s)**: Wanqing Hou, Qihan Wang, Boyong Long
- **Copyright**: Copyright © 2025 Wanqing Hou, Qihan Wang, Boyong Long (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02828 (`arXiv:2502.02828v1`); arXiv math.CV (2025-02-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers all compiled mathematical definitions, preliminary lemmas, main theorems, sharpness proofs, and remarks in Sections 1–3 of `main.tex` (`arXiv:2502.02828`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Classical and one-parameter Bohr-type inequalities (Section 1)**:
  - Classical Bohr inequality (Equation (1.1), `classicalBohr_le_one`, `classicalBohr_sharp`) with sharp radius $1/3$.
  - Kayumov–Ponnusamy Bohr–Rogosinski inequalities (Theorem 1.1, `kayumovPonnusamy_first_le_one`, `kayumovPonnusamy_first_sharp`, `kayumovPonnusamy_second_le_one`, `kayumovPonnusamy_second_sharp`) with sharp radii $\sqrt{5} - 2$ and $1/3$.
  - Liu–Shang–Xu higher-derivative inequality (Theorem 1.2, `liuShangXu_bohr_le_one`) for $N \ge 2$ on $|z| \le R_N$, together with a counterexample (`not_liuShangXu_bohr_sharp_two`) showing that $R_N$ is not sharp under $a_0 = \cdots = a_{N-1} = 0$ (see `## Formalization Notes`).
  - Wu–Wang–Long one-parameter Bohr inequality (Theorem 1.3, `wuWangLong_bohr_le_one`, `wuWangLong_bohr_sharp`).
- **Analytic and algebraic lemmas (Section 2)**:
  - Schwarz–Pick contraction and Möbius equality rigidity (Lemma 2.1).
  - Wiener's coefficient bound $|a_n| \le 1 - |a_0|^2$ for $n \ge 1$ (Lemma 2.2).
  - Auxiliary monotonicity function $\Phi(x) = x^p + A(1 - x^2)$ (Lemma 2.3), including boundary counterexamples at $(p, A) = (2, 1)$ and $x = 0$ ($1 < p \le 2$) and the sharp repaired positivity and monotonicity theorems (`deriv_phiAux_pos`, `monotoneOn_phiAux`, `monotoneOn_phiAux_of_nonneg`; see `## Formalization Notes`).
  - Dai–Pan higher-order Schwarz–Pick derivative bound (Lemma 2.4).
  - Mean-value inequalities for real powers (Lemma 2.5).
  - Root comparison $r_{1,t} \lessgtr r_{2,t}$ across the unique root $t_* \in (0, 1)$ of $t^4 - 8t^3 + 7t^2 + 4t - 4 = 0$ (Lemma 2.6).
- **Two-parameter generalized Bohr-type inequalities (Section 3)**:
  - **Theorem 3.1**: $|f(z)|^p + \lambda \sum_{k=1}^{\infty} |a_k| |z|^k \le 1$ for $|z| \le R_{\lambda,p}$ across Regime I ($0 < p \le 1, \lambda > 0$) and Regime II ($1 < p \le 3/2, 0 < \lambda \le 9p/10$), with full sharpness (`powerBohr_le_one`, `powerBohr_sharp`).
  - **Theorem 3.2**: $|f(z)|^p + \lambda \sum_{k=1}^{\infty} |f^{(k)}(z)/k!| |z|^k \le 1$ for $|z| \le r_{\lambda,p} < 1/2$ ($\lambda > 0, 0 < p \le 1$), with full sharpness across all three radius regimes $r < 1/2$, $r = 1/2$, and $1/2 < r < 1$ (`derivPowerBohr_le_one`, `derivPowerBohr_sharp`).
  - **Theorem 3.3**: $t |f(z)|^p + (1 - t) \sum_{k=0}^{\infty} |a_k| |z|^k \le 1$ for $|z| \le R_{t,p}$ ($t \in (0, 1), p \in (0, 1]$), with full sharpness and the limit $R_{t,p} \to 1/3$ as $t \to 0^+$ (`convexBohr_le_one`, `convexBohr_sharp`, `tendsto_convexBohrRadius_zero_right`).
  - **Theorem 3.4**: $t |f(z)| + (1 - t) \sum_{k=1}^{\infty} |f^{(k)}(z)/k!| |z|^k + (1 - t) |a_0| \le 1$ for $|z| \le r_t = \min(r_{1,t}, r_{2,t}) < 1/2$, proved uniformly across $(0, 1)$ including the crossover point $t = t_*$ (`convexDerivBohr_le_one`).

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2502_02828.lean` | Exports all submodules below |
| Section 1 (Equation (1.1), Theorems 1.1–1.3) | `Papers/arxiv_2502_02828/PriorBohr.lean` | `classicalBohr_le_one`, `classicalBohr_sharp`, `kayumovPonnusamy_first_le_one`, `kayumovPonnusamy_second_le_one`, `liuShangXuRadius`, `liuShangXu_bohr_le_one`, `not_liuShangXu_bohr_sharp_two`, `wuWangLongRadius`, `wuWangLong_bohr_le_one` |
| Section 2 (Lemmas 2.1–2.6) | `Papers/arxiv_2502_02828/Lemmas.lean` | `IsDiskAutomorphism`, `schwarzPick_pseudoHyperbolic_eq_iff`, `schwarzPick_deriv_eq_iff`, `wiener_taylorCoeffZero_le`, `phiAux`, `deriv_phiAux_pos`, `monotoneOn_phiAux_of_nonneg`, `daiPan_iteratedDeriv_div_factorial_le`, `rpow_sub_rpow_ge_right`, `rpow_sub_rpow_ge_left`, `tStar`, `r₁`, `r₂`, `r₁_lt_r₂_of_lt_tStar`, `r₂_lt_r₁_of_tStar_lt` |
| Section 3 (Theorems 3.1–3.2) | `Papers/arxiv_2502_02828/PowerBohr.lean` | `IsPowerBohrRegimeI`, `IsPowerBohrRegimeII`, `powerBohrRadius`, `powerBohr_le_one`, `powerBohr_sharp`, `derivPowerBohrRadius`, `derivPowerBohr_le_one`, `derivPowerBohr_sharp` |
| Section 3 (Theorems 3.3–3.4) | `Papers/arxiv_2502_02828/ConvexBohr.lean` | `convexBohrRadius`, `convexBohr_le_one`, `convexBohr_sharp`, `tendsto_convexBohrRadius_zero_right`, `convexDerivBohrRadius`, `convexDerivBohr_le_one` |
