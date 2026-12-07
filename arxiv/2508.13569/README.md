# Revisiting the Geometrically Decaying Step Size: Linear Convergence for Smooth or Non-Smooth Functions (`arXiv:2508.13569v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jihun Kim's paper *Revisiting the Geometrically Decaying Step Size: Linear Convergence for Smooth or Non-Smooth Functions* (`arXiv:2508.13569v3`).

## Source & Attribution

- **Title**: *Revisiting the Geometrically Decaying Step Size: Linear Convergence for Smooth or Non-Smooth Functions*
- **Author(s)**: Jihun Kim
- **Copyright**: Copyright © 2025 Jihun Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13569 (`arXiv:2508.13569v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`; see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, remarks, lemmas, examples, algorithms, and theorems of `sample.tex` (`arXiv:2508.13569v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using Hilbert-space and finite-dimensional Euclidean Clarke generalized gradients (`VariationalAnalysis.clarkeGradSubdiff`) and weak convexity (`NonsmoothOptimization.IsWeaklyConvex`).

## Formalization Notes

Two mild hypothesis clarifications identified while formalizing `sample.tex` (`arXiv:2508.13569v3`) are accompanied by explicit counterexamples and repaired statements in Lean:

1. **Zero generalized subgradients in Assumption 1, eq. (1), and Remark 2** (`sample.tex`, `arXiv:2508.13569v3`, Section 2):
   - Equation (1) in Assumption 1 defines $\bar{\mu}$ via an inner infimum over $u \in \partial^\circ f(x) \setminus \{0\}$. The surrounding prose and Remark 2 deduce $0 \notin \partial^\circ f(x)$ for every $x \in S \setminus \mathcal{X}^*$ from Lemma 1, which assumes $\langle u, x - x^* \rangle > 0$ for *all* $u \in \partial^\circ f(x)$. If $\partial^\circ f(x) = \{0\}$ at a non-minimizer $x \in S \setminus \mathcal{X}^*$, the inner infimum over $\partial^\circ f(x) \setminus \{0\}$ is empty ($+\infty$ in $[-\infty, +\infty]$), so $\bar{\mu} > 0$ can hold while $0 \in \partial^\circ f(x)$.
   - **Counterexample**: The smooth polynomial $f(x) = \frac{1}{4} x^4 - \frac{4}{3} x^3 + 2 x^2$ on $\mathbb{R}$ ($f'(x) = x(x - 2)^2$) with $x_0 = 3$ has unique global minimizer $\mathcal{X}^* = \{0\}$, $S = [-3, 3]$, and $\bar{\mu} = 1 > 0$, yet $0 \in \partial^\circ f(2) = \{0\}$ at $2 \in S \setminus \mathcal{X}^*$. Formalized as `Papers.arxiv_2508_13569.rawPositiveConditionNumber_not_imp_zero_notMem` in `Papers/arxiv_2508_13569/ConditionNumber.lean`.
   - **Repair**: `Papers.arxiv_2508_13569.HasPositiveConditionNumber` explicitly includes $(0 : E) \notin \partial^\circ f(x)$ for all $x \in S \setminus \mathcal{X}^*$ (while `RawPositiveConditionNumber` records the literal infimum predicate). In Lemmas 2 and 3 (`hasPositiveConditionNumber_of_weaklyConvex_sharp`, `hasPositiveConditionNumber_of_quasarConvex_sharp`), this exclusion holds automatically from the sharpness lower bounds.

2. **Early termination and non-unique minimizers in Algorithm 1, Theorem 1, Algorithm 2, and Theorem 2** (`sample.tex`, `arXiv:2508.13569v3`, Section 3):
   - Both Algorithm 1 and Algorithm 2 terminate (`Break`) whenever $0 \in \partial^\circ f(x_t)$. When $\mathcal{X}^*$ contains more than one minimizer (possible in dimension $1$ or when $x_0 \in \mathcal{X}^*$), a trajectory may enter $\mathcal{X}^*$ at a minimizer $x_T \neq x^*$, triggering `Break` with $\|x_T - x^*\| > 0$, after which the geometric bound against $x^*$ in Theorem 1 or Theorem 2 fails if the stopped sequence stays at $x_T$.
   - **Counterexamples**: For the $1$-Lipschitz convex function $f(x) = \max(0, x)$ on $\mathbb{R}$ ($\mathcal{X}^* = (-\infty, 0]$), $x_0 = 1$, and $x^* = -10 \in \mathcal{X}^*$, `HasPositiveConditionNumber f 1` holds with $\bar{\mu} = 1$, yet Algorithm 1 ($r = \frac{1}{2}$) and Algorithm 2 ($\beta = \frac{1}{2}$, $R = \frac{11}{2}$, $r = 1$) both reach $x_1 = -\frac{9}{2} \in \mathcal{X}^*$ and terminate with $\|x_t - x^*\| = \frac{11}{2}$ for all $t \ge 1$. Formalized as `Papers.arxiv_2508_13569.theorem1_counterexample_nonunique` and `Papers.arxiv_2508_13569.theorem2_counterexample_nonunique` in `Papers/arxiv_2508_13569/SubgradientDescent.lean`.
   - **Repair**: Both the pre-termination geometric bounds (`theorem1_active`, `theorem2_active`, with stopping optimality `theorem1_break_mem_minimizers`, `theorem2_break_mem_minimizers`), the all-step geometric and R-linear convergence theorems when $\mathcal{X}^* = \{x^*\}$ (`theorem1_of_unique_minimizer`, `theorem2_of_unique_minimizer`), and the automatic dimension $n \ge 2$ all-step corollaries (`theorem1_of_two_le`, `theorem2_of_two_le`, via `unique_minimizer_of_hasPositiveConditionNumber_of_two_le`) are formalized.

## Module Structure

- `Papers/arxiv_2508_13569.lean`: Root umbrella re-exporting all paper modules.
- `Papers/arxiv_2508_13569/ConditionNumber.lean`: Global minimizers $\mathcal{X}^*$, distance sublevel set $S$, extended-real Clarke condition number $\bar{\mu}$, `RawPositiveConditionNumber`, `HasPositiveConditionNumber`, `IsQuasarConvexWith`, nonempty/closed/convex Clarke subdifferentials and Cauchy–Schwarz upper bound $\bar{\mu} \le 1$ (Remark 1), first-order Clarke optimality equivalence (Lemma 1 & Remark 2), closedness and convexity of minimizers, and the zero-subgradient counterexample.
- `Papers/arxiv_2508_13569/MinimizerUniqueness.lean`: Automatic uniqueness of global minimizers under `HasPositiveConditionNumber` in Hilbert spaces of dimension $\ge 2$ and $\mathbb{R}^n$ ($n \ge 2$) when $x_0 \notin \mathcal{X}^*$.
- `Papers/arxiv_2508_13569/SufficientConditions.lean`: Sufficient conditions for a positive condition number under weak convexity and sharpness (Lemma 2) and under quasar convexity and sharpness (Lemma 3), together with minimizer uniqueness under sharpness and Hilbert-space witnesses.
- `Papers/arxiv_2508_13569/Examples.lean`: Full verification of Examples 1–4 from Section 2:
  1. $f_1(x) = |3x| + \sin |x|$ (nonconvex, $\bar{\mu} = 1$);
  2. $f_2(x) = \int_0^{|x|} (3 + \cos(s^3))\,ds$ (not $\rho$-weakly convex for any $\rho \in \mathbb{R}$, $\bar{\mu} = 1$);
  3. $f_3(x) = e^{-1/x^4}$ ($x \neq 0$), $f_3(0) = 0$ (not $\gamma$-quasar convex for any $\gamma \in \mathbb{R}$, $\bar{\mu} = 1$);
  4. $f_4(x_1, x_2) = x_1^2 + x_2^2$ (quadratic growth without sharpness, $\bar{\mu} = 1$).
- `Papers/arxiv_2508_13569/SubgradientDescent.lean`: Generalized subgradient descent with exact initial distance (Algorithm 1, Theorem 1) and estimated distance bound $R$ (Algorithm 2, Theorem 2, Remark 3), R-linear convergence rates (for unique minimizers and automatically for $n \ge 2$, $x_0 \notin \mathcal{X}^*$), non-unique minimizer counterexamples, and concrete trajectory instantiations on Examples 1 and 4.
