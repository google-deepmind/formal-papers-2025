# Formalization of *An Alternate Method for Finding Particular Solutions of Nonhomogeneous Differential Equations*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Ashot Djrbashian and Milena Safaryan, *An Alternate Method for Finding Particular Solutions of Nonhomegeneous Differential Equations* (`arXiv:2503.07616v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Ashot Djrbashian and Milena Safaryan, *An Alternate Method for Finding Particular Solutions of Nonhomegeneous Differential Equations* (`arXiv:2503.07616v2`, `Nonhomogeneous_equations.tex`), the following three algebraic and sign discrepancies were identified in Section 3 and resolved with verified formulations and compiling counterexamples in [`VariableCoefficients.lean`](Papers/arxiv_2503_07616/VariableCoefficients.lean):

1. **Section 3, Example 1 — Intermediate antiderivative prefactor (`Nonhomogeneous_equations.tex`, line 106)**:
   - **Preprint statement**: For $y'' + 5y' + 6y = e^t \cos t$ with roots $r_1 = -2, r_2 = -3$, the intermediate integral is written as
     $$\int e^{3t}(e^t \cos t)\,dt = \int e^{4t}\cos t\,dt = \frac{e^t}{17}(\sin t + 4\cos t).$$
   - **Note**: The antiderivative of $e^{4t}\cos t$ is $\frac{e^{4t}}{17}(\sin t + 4\cos t) + C$; the printed expression $\frac{e^t}{17}(\sin t + 4\cos t)$ already incorporates the prefactor $e^{-3t}$ of $\phi(t) = e^{-3t}\int e^{4t}\cos t\,dt$, which is why the subsequent outer integral (line 109) yields the valid particular solution $y_p(t) = \frac{e^t}{170}(11\cos t + 7\sin t)$.
   - **Formalization**: [`hasDerivAt_example1Antideriv`](Papers/arxiv_2503_07616/Examples.lean) verifies $\frac{d}{dt}\left[\frac{e^{4t}}{17}(\sin t + 4\cos t)\right] = e^{4t}\cos t$, [`shiftOp_neg_three_example1Phi`](Papers/arxiv_2503_07616/Examples.lean) and [`shiftOp_neg_two_example1Particular`](Papers/arxiv_2503_07616/Examples.lean) verify the sequential first-order equations, and [`erratum_example1_antideriv_ne`](Papers/arxiv_2503_07616/VariableCoefficients.lean) proves at $t = 0$ that $\frac{d}{dt}\left[\frac{e^t}{17}(\sin t + 4\cos t)\right]\big|_{t=0} = \frac{5}{17} \neq 1 = e^{4\cdot 0}\cos 0$.

2. **Section 3, Example 3 — Sign of real part in initial complex factorization (`Nonhomogeneous_equations.tex`, lines 144, 146–147)**:
   - **Preprint statement**: After finding the roots $1 \pm 2i$ of $r^2 - 2r + 5 = 0$, lines 144, 146, and 147 write $(D - (-1+2i)I)(D - (-1-2i)I)y = \sin t$, $y(t) = c_1 e^{(-1+2i)t} + c_2 e^{(-1-2i)t}$, and $\phi = (D - (-1-2i)I)y$.
   - **Note**: Replacing $1 \pm 2i$ by $-1 \pm 2i$ yields $(D - (-1+2i)I)(D - (-1-2i)I) = D^2 + 2D + 5I \neq D^2 - 2D + 5I$, and $e^{(-1\pm 2i)t}$ solves $y'' + 2y' + 5y = 0$ rather than $y'' - 2y' + 5y = 0$. In lines 148 and 153 the derivation reverts to the true roots $1 \pm 2i$, yielding the valid particular solution $y_p(t) = \frac{1}{10}\cos t + \frac{1}{5}\sin t$.
   - **Formalization**: [`shiftOp_example3PhiC`](Papers/arxiv_2503_07616/Examples.lean), [`shiftOp_example3ParticularC`](Papers/arxiv_2503_07616/Examples.lean), and [`secondOrderOp_example3Particular`](Papers/arxiv_2503_07616/Examples.lean) formalize the derivation with the roots $1 \pm 2i$, and [`erratum_example3_factorization_ne`](Papers/arxiv_2503_07616/VariableCoefficients.lean) verifies that $y(t) = e^{(-1+2i)t}$ is annihilated by $(D - (-1+2i)I)(D - (-1-2i)I)$ while $(D^2 - 2D + 5I)y(0) = -4 - 8i \neq 0$.

3. **Section 3, Example 5 — Variable-coefficient product expansion and lower-order term (`Nonhomogeneous_equations.tex`, lines 192, 194)**:
   - **Preprint statement**: Expanding $(D + a x^n I)(D + b x^m I)$ is written as
     $$D^2 + (a x^n + b x^m)D + (a n x^{n-1} + b m x^{m-1} + a b x^{n+m})I,$$
     and setting $m = n$, $b = -a$ is stated to factor $y'' - a^2 x^{2n} y = q$ as $(D + a x^n I)(D - a x^n I)y = q(x)$ (with a minor typographical $(D - a^n x I)y$ in prose at line 198).
   - **Note**: Applying the product rule to $(D + a x^n I)(y' + b x^m y)$ differentiates only $b x^m y$, giving $y'' + (a x^n + b x^m)y' + (b m x^{m-1} + a b x^{n+m})y$ without the $+ a n x^{n-1}$ term. Consequently, for $m = n$ and $b = -a$,
     $$(D + a x^n I)(D - a x^n I)y = y'' - (a n x^{n-1} + a^2 x^{2n})y,$$
     which differs from $y'' - a^2 x^{2n}y$ by $-a n x^{n-1}y$ whenever $a \neq 0$ and $n \neq 0$. The sequential integrating-factor formulas in lines 204 and 208 solve $(D + a x^n I)(D - a x^n I)y = q(x)$, i.e., $y'' - (a n x^{n-1} + a^2 x^{2n})y = q(x)$, for $n \neq -1$.
   - **Formalization**: [`varShiftOp_comp`](Papers/arxiv_2503_07616/VariableCoefficients.lean), [`varShiftOp_symm_comp`](Papers/arxiv_2503_07616/VariableCoefficients.lean), and [`varSecondOrderParticular_solves`](Papers/arxiv_2503_07616/VariableCoefficients.lean) formalize the exact expansion, symmetric factorization, and sequential integrating-factor solution, while [`erratum_example5_factorization_ne`](Papers/arxiv_2503_07616/VariableCoefficients.lean) evaluates $a = 1$, $n = 1$, $y(x) = 1$ at $x = 1$, obtaining $(D + x I)((D - x I)y)(1) = -2 \neq -1 = y''(1) - 1^2 \cdot 1^{2\cdot 1} y(1)$.

## Source & Attribution

- **Title**: *An Alternate Method for Finding Particular Solutions of Nonhomegeneous Differential Equations*
- **Author(s)**: Ashot Djrbashian, Milena Safaryan
- **Copyright**: Copyright © 2025 Ashot Djrbashian, Milena Safaryan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07616 (`arXiv:2503.07616v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Overview

All declarations live inside `namespace Papers.arxiv_2503_07616` and are re-exported by `Papers/arxiv_2503_07616.lean`:

- [`Papers/arxiv_2503_07616/Basic.lean`](Papers/arxiv_2503_07616/Basic.lean) (Sections 1 and 2, equations `(1)–(7)`):
  - Defines the differentiation operator `diffOp`, the shifted first-order linear differential operator `shiftOp r` representing $D - r I$, the second-order operator `secondOrderOp a b` representing $D^2 + a D + b I$, and the characteristic polynomial `charPoly a b` over any `RCLike` scalar field `𝕜` (specializing uniformly to both `ℝ` and `ℂ`).
  - Proves the linear superposition principle (`secondOrderOp_add_homog`), characteristic polynomial factorization (`charPoly_eq_mul_of_roots`), operator factorization $(D - r_1 I)(D - r_2 I) = D^2 + a D + b I$ (`shiftOp_comp_eq_secondOrderOp`), and commutativity (`shiftOp_comm`).
  - Formalizes the first-order integrating-factor particular solution in both antiderivative form (`firstOrderAntiderivSol`) and definite-integral form (`firstOrderParticular`), the sequential second-order double-integral particular solution (`secondOrderAntiderivSol`, `secondOrderParticular`, `secondOrderOp_secondOrderParticular`), and the $n$-th order inductive extension (`iterShiftOp`, `iterShiftParticular`, `iterShiftOp_iterShiftParticular`).
- [`Papers/arxiv_2503_07616/Examples.lean`](Papers/arxiv_2503_07616/Examples.lean) (Section 3, Examples 1–4, equations `(8)–(11)`):
  - Verifies both the intermediate first-order functions $\phi(t)$ and the final particular solutions $y_p(t)$ for:
    1. $y'' + 5y' + 6y = e^t \cos t$ with distinct real roots $-2, -3$ (`example1Particular`, `secondOrderOp_example1Particular`).
    2. $y'' - 4y' + 4y = t^3 e^{2t}$ with repeated real root $2$ (`example2Particular`, `secondOrderOp_example2Particular`).
    3. $y'' - 2y' + 5y = \sin t$ with complex conjugate roots $1 \pm 2i$ via Euler's formula (`example3PhiC`, `example3ParticularC`, `example3Particular`, `secondOrderOp_example3Particular`).
    4. $y'' + 4y' + 4y = e^{-2t} \ln t$ on $(0, \infty)$ with repeated real root $-2$ (`example4Particular`, `secondOrderOp_example4Particular`).
- [`Papers/arxiv_2503_07616/VariableCoefficients.lean`](Papers/arxiv_2503_07616/VariableCoefficients.lean) (Section 3, Example 5, equation `(12)`, and formalization notes counterexamples):
  - Defines the variable-coefficient operator `varShiftOp a n` representing $D + a x^n I$ for $x > 0$ and $n \in \mathbb{R}$, proves the exact product expansion of $(D + a x^n I)(D + b x^m I)$ (`varShiftOp_comp`), establishes the symmetric factorization $(D + a x^n I)(D - a x^n I) = D^2 - (a n x^{n-1} + a^2 x^{2n}) I$ (`varShiftOp_symm_comp`), and proves that the sequential integrating-factor formula (`varSecondOrderParticular`, `varSecondOrderParticular_solves`) solves $(D + a x^n I)(D - a x^n I) y = q(x)$ on $(0, \infty)$ for all $n \neq -1$.
  - Provides compiling counterexamples (`erratum_example1_antideriv_ne`, `erratum_example3_factorization_ne`, `erratum_example5_factorization_ne`) documenting the algebraic and sign discrepancies detailed in `## Formalization Notes`.
- `## Formalization Notes`: records the three statement discrepancies identified in `Nonhomogeneous_equations.tex` (`arXiv:2503.07616v2`).
