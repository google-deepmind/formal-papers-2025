# $C^2$-Lusin Approximation of Convex Functions: One Variable Case

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$C^2$-Lusin approximation of convex functions: one variable case*
- **Author(s)**: Paweł Goldstein, Piotr Hajłasz
- **Copyright**: Copyright © 2025 Paweł Goldstein, Piotr Hajłasz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22975 (`arXiv:2505.22975v2`); arXiv math.CA (2025), compiled LaTeX source `GHN_v3_May_2025.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This formalization verifies in Lean 4 under standard Lean axioms with zero `sorry`s the theorems of Paweł Goldstein and Piotr Hajłasz, *"$C^2$-Lusin approximation of convex functions: one variable case"* (`arXiv:2505.22975v2`).

Every theorem, lemma, and corollary proved in the paper is formalized under standard Lean axioms—including the one-dimensional $C^{1,1}$ convex Lusin reduction (proved from Alexandrov's second-order differentiability theorem and measure-theoretic perfect kernels) and the one-dimensional $C^2$ Whitney extension theorem (proved via quintic Hermite polynomials)—while the open higher-dimensional obstruction problem (`Conjecture 1.4`) is formulated as the `Prop` predicate `Convex.C2LusinBallObstructionConjecture`:

- **Main Approximation Theorem (`theoremT3`, `theoremT3_subtype`, `theoremT3_of_isOpen_convex`)**: For every extended-real open interval $(a, b) \subseteq \mathbb{R}$ (`Real.eIoo a b`, $-\infty \le a < b \le \infty$), every convex function $f \colon (a, b) \to \mathbb{R}$, every $\varepsilon_0 > 0$, and every continuous gauge $\varepsilon \colon (a, b) \to (0, \infty)$, there exists a convex function $g \in C^2(a, b)$ satisfying
  $$\mathcal{L}^1\bigl(\{x \in (a, b) : f(x) \neq g(x)\}\bigr) < \varepsilon_0 \qquad \text{and} \qquad |f(x) - g(x)| < \varepsilon(x) \quad \text{for all } x \in (a, b).$$
- **Boundary Continuity Remark (`theoremT3_continuousOn_Icc`, `theoremT3_continuousOn_Icc_const`)**: When $-\infty < a < b < \infty$ and $f$ is convex on $(a, b)$ and continuous on $[a, b]$, for every $\varepsilon_0 > 0$ and every continuous gauge $\varepsilon \colon (a, b) \to (0, \infty)$, $g$ can be chosen in $C^2(a, b) \cap C([a, b])$ convex on $[a, b]$ with $g(a) = f(a)$, $g(b) = f(b)$, $\mathcal{L}^1(\{x \in (a, b) : f(x) \neq g(x)\}) < \varepsilon_0$, and $|f(x) - g(x)| < \varepsilon(x)$ on $(a, b)$ (and uniformly $< \eta$ on $[a, b]$ for constant $\eta > 0$).
- **Higher-Dimensional Obstruction Conjecture (`Conjecture 1.4`)**: Stated as the canonical predicate `Convex.C2LusinBallObstructionConjecture` ($n \ge 2$), accompanied by an unconditional proof that no such obstruction occurs on the $1$-dimensional open unit ball (`not_c2LusinBallObstruction_one`) and a conditional extraction theorem (`exists_c2LusinObstruction_of_conjecture`) assuming `Convex.C2LusinBallObstructionConjecture`.
- **Section 1 $C^{1,1} \setminus C^2$ Flat-Bridge Counterexample (`counterexampleFun`)**: Formal verification that the function $f(x) = x^2$ ($x \le 0$), $0$ ($0 \le x \le 1$), $(x-1)^2$ ($x \ge 1$) is convex and $C^{1,1}(\mathbb{R})$ with $2$-Lipschitz derivative, fails to be $C^2(\mathbb{R})$, coincides with a globally $C^2$ (non-convex) function on $\mathbb{R} \setminus (0, 1)$, yet admits no convex $C^2(\mathbb{R})$ function agreeing with it on $\mathbb{R} \setminus (0, 1)$.
- **Section 2.1 Special Case**: Explicit tent-density second-derivative interpolation (`specialInterpolant`), the $4\varepsilon_i$ curvature estimate (`lemmaT5`), cofinite $C^2$ convergence across complementary intervals (`corollaryT6`), disjoint-interval $C^2$ convex series gluing (`lemmaT8`, `lemmaT8_univ`), and the bounded-interval convex $C^2$-Lusin approximation theorem (`lemmaT9`, `lemmaT9_perfect`).
- **Section 2.2 Technical Lemmata**: Unconditional two-interval convex $C^2$ gluing (`lemmaT11`) and the three-point convex oscillation estimate (`lemmaT10`, `lemmaT10_pointwise`).

*(The Introduction's higher-dimensional background theorems cited from Azagra–Cappello–Hajłasz, Azagra–Hajłasz, and Azagra–Drake–Hajłasz—Theorems 1.1 and 1.2—are prior literature context; in one dimension, the self-contained convex $C^{1,1}$ Lusin approximation `ConvexOn.exists_c11_lusin_oneDim` is proved directly in Lean under standard Lean axioms.)*

---

## Source-to-Lean Correspondence

All paper-specific definitions, theorems, and non-vacuity benchmarks reside in `namespace Papers.arxiv_2505_22975`:

| Paper Item (`GHN_v3_May_2025.tex`) | Description | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1 Example (lines 287–298) | $C^{1,1} \setminus C^2$ flat-bridge counterexample on $\mathbb{R}$ | `counterexampleFun`, `lipschitzWith_deriv_counterexampleFun`, `not_contDiff_two_counterexampleFun`, `not_exists_convex_contDiff_two_eqOn_compl_Ioo_counterexampleFun` | [GluingAndEstimates.lean](Papers/arxiv_2505_22975/GluingAndEstimates.lean) |
| Theorem 1.3 | General 1D convex $C^2$-Lusin & weighted-uniform approximation on `Real.eIoo a b` | `theoremT3`, `theoremT3_subtype`, `theoremT3_of_isOpen_convex` | [GeneralCase.lean](Papers/arxiv_2505_22975/GeneralCase.lean) |
| Boundary remark (lines 275–276) | Continuous convex $C^2(a, b) \cap C([a, b])$ endpoint preservation | `theoremT3_continuousOn_Icc`, `theoremT3_continuousOn_Icc_const` | [GeneralCase.lean](Papers/arxiv_2505_22975/GeneralCase.lean) |
| Conjecture 1.4 | Higher-dimensional ($n \ge 2$) ball obstruction & $n = 1$ sharpness | `higherDimC2LusinConjecture_iff`, `not_c2LusinBallObstruction_one`, `exists_c2LusinObstruction_of_conjecture` | [GeneralCase.lean](Papers/arxiv_2505_22975/GeneralCase.lean) |
| Lemma 2.1 | Bounded-interval convex $C^2$-Lusin approximation | `lemmaT9`, `lemmaT9_perfect` | [SpecialCase.lean](Papers/arxiv_2505_22975/SpecialCase.lean) |
| Lemma 2.2 (`\label{T5}`, `\eqref{eq13}`–`\eqref{eq17}`) | Tent-density interpolant bound $0 \le u_i'' \le 4\varepsilon_i$ on $[a_i, b_i]$ | `endpointAvgMax`, `specialInterpolant`, `lemmaT5` | [SpecialInterpolant.lean](Papers/arxiv_2505_22975/SpecialInterpolant.lean) |
| Corollary 2.3 (`\label{T6}`, `\eqref{eq18}`, `\eqref{eq19}`) | Cofinite $C^2$ sup-norm convergence across complementary intervals | `corollaryT6` | [SpecialInterpolant.lean](Papers/arxiv_2505_22975/SpecialInterpolant.lean) |
| Lemma 2.4 | Disjoint-interval convex $C^2$ splicing on $(a, b)$ | `splicedApprox`, `lemmaT8`, `lemmaT8_univ` | [Splicing.lean](Papers/arxiv_2505_22975/Splicing.lean) |
| Lemma 2.5 | Two-interval convex $C^2$ gluing on $[\alpha, \delta]$ | `lemmaT11` | [GluingAndEstimates.lean](Papers/arxiv_2505_22975/GluingAndEstimates.lean) |
| Lemma 2.6 | Three-point convex oscillation bound $\sup_{[\alpha,\gamma]} \|f - g\| \le 2L\|\gamma - \alpha\|$ | `lemmaT10_pointwise`, `lemmaT10` | [GluingAndEstimates.lean](Papers/arxiv_2505_22975/GluingAndEstimates.lean) |

---

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2505_22975'
```
