# Formalization of `arXiv:2509.07565v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Characterization of gH-partial derivatives and gH-Product for Interval-Valued Functions*
- **Author(s)**: Amir Suhail, Tauheed, Akhlad Iqbal
- **Copyright**: Copyright © 2025 Amir Suhail, Tauheed, Akhlad Iqbal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07565 (`arXiv:2509.07565v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, remarks, notes, and illustrative examples in `Gradient.tex` (`arXiv:2509.07565v1`, initial posting 2025-09-09), including a complete self-contained proof of D. Qiu's one-dimensional gH-differentiability characterization theorem invoked in the proof of Theorem 3.1. A minor domain condition in Example 3.5 (`Gradient.tex`, lines 783–817) is formalized together with its counterexample and sharp open-domain repair; see `## Formalization Notes` below.

Closed bounded nonempty intervals $\mathcal{I}(\mathbb{R})$ are represented by Mathlib's `NonemptyInterval ℝ`, equipped with the canonical interval arithmetic, generalized Hukuhara difference `NonemptyInterval.ghSub`, scalar multiplication `NonemptyInterval.smulReal`, interval dot product `NonemptyInterval.piDotInterval`, Hausdorff metric `NonemptyInterval.ghDist` (`MetricSpace (NonemptyInterval ℝ)`), and generalized Hukuhara derivatives `NonemptyInterval.HasGHDerivAt`, `NonemptyInterval.HasGHPartialDerivAt`, `NonemptyInterval.ghPartialDeriv`, and `NonemptyInterval.ghGrad` from `PaperLib.Analysis.IntervalCalculus.{Dominance, Topology, Subdifferential}`. Euclidean space $\mathbb{R}^n$ is represented by `Fin n → ℝ`.

## Formalization Notes

1. **Example 3.5 (`Gradient.tex`, lines 783–817, `arXiv:2509.07565v1`): domain of well-definedness for the piecewise interval-valued function.**
   - *Source statement*: Example 3.5 states $\tilde{h} : \mathbb{R}^2 \to \mathcal{I}(\mathbb{R})$ with $\tilde{h}(x, y) = [x, 2x + 1 + |y|]$ for $x < 0$, $[0, 1]$ at $(x, y) = (0, 0)$, $[x, x^2 + 2x + 1]$ for $x > 0, x \in \mathbb{Q}$, and $[2x, x^2 + x + 1]$ for $x > 0, x \in \mathbb{Q}^c$.
   - *Domain observation*: By Definition 2.1 (`Gradient.tex`, lines 199–206), an interval-valued function on its domain must satisfy $\tilde{h}^L(x, y) \le \tilde{h}^U(x, y)$ at every point. On the $x < 0$ branch, $x \le 2x + 1 + |y|$ holds if and only if $x \ge -1 - |y|$. Whenever $x < -1 - |y|$ (for instance at $(x, y) = (-2, 0)$, where $\tilde{h}^U(-2, 0) = -3 < -2 = \tilde{h}^L(-2, 0)$), the stated formula does not define a closed interval in $\mathcal{I}(\mathbb{R})$. This counterexample is formally proved under standard Lean axioms in `Papers.arxiv_2509_07565.example3_5_raw_not_valid_on_R2` (`Papers/arxiv_2509_07565/GHPartialExamples.lean`).
   - *Sharp repair*: Restricting the domain to the open neighborhood $\mathcal{S} = \{(x, y) \in \mathbb{R}^2 : -1 - |y| < x\}$ of $(0, 0)$ (consistent with the general open-domain setting $\tilde{h} : \mathcal{S} \overset{\text{open}}{\subseteq} \mathbb{R}^n \to \mathcal{I}(\mathbb{R})$ of Theorem 3.1) preserves the exact stated endpoint formulas on $\mathcal{S}$ (`example3_5_domain`, `example3_5_domain_isOpen`, `zero_mem_example3_5_domain`, `example3_5_rawL_le_rawU_on_domain`, `example3_5_fun_eq_raw_on_domain`), and the paper's claimed conclusion $\frac{\partial \tilde{h}}{\partial x}(0, 0) = [1, 2]$ holds verbatim via Theorem 3.1(iii) both within $\mathcal{S}$ and unrestrictedly (`example3_5_hasGHPartialDerivAt`).
2. **Boundary line $x = 0, y \ne 0$ in Examples 3.3–3.6 (`Gradient.tex`, lines 539–545, 656–662, 786–792, 821–828):**
   - The piecewise displays in Examples 3.3–3.6 list cases for $x > 0$, $(x, y) = (0, 0)$, and $x < 0$, leaving $x = 0, y \ne 0$ unspecified. Since the partial derivative with respect to $x$ at $(0, 0)$ evaluates only along the slice $y = 0$, extending the $x = 0$ branch consistently (matching the value at $(0, 0)$) does not affect any conclusion.
3. **Unconditional orthogonality equivalence in Proposition 3.2(iv) (`Papers.arxiv_2509_07565.ghProd_eq_zero_iff`):**
   - Proposition 3.2(iv) (`Gradient.tex`, line 951) states $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = 0 \iff \nu \perp k^L \land \nu \perp k^U$ under the assumption $\nu \ne 0$. Because the equivalence holds unconditionally for all $\nu \in \mathbb{R}^n$ (including $\nu = 0$), `ghProd_eq_zero_iff` establishes the full equivalence and `ghProd_orthogonal_example` verifies the nonzero witness $v = (1, -2)$.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_07565/IntervalArithmetic.lean` | Section 2 recalls of canonical `NonemptyInterval.smulReal`, `NonemptyInterval.ghSub`, `ghSub_spec`, Proposition 2.1 (`smulInterval_ghSub`), Hausdorff distance `NonemptyInterval.ghDist`, and metric convergence `tendsto_nonemptyInterval_iff`. |
| `Papers/arxiv_2509_07565/GHDifferentiability1D.lean` | One-dimensional gH-derivative (`NonemptyInterval.HasGHDerivAt`, Definition 2.2), one-sided gH-derivatives `HasRightGHDerivAt` / `HasLeftGHDerivAt`, real one-sided derivatives bridged to Mathlib `HasDerivWithinAt` / `HasDerivAt`, right/left complementarity `IsRightComplementary` / `IsLeftComplementary` (Definition 3.2), and D. Qiu's four-case characterization `hasGHDerivAt_iff`. |
| `Papers/arxiv_2509_07565/GHPartialGradient.lean` | Generalized Hukuhara partial derivatives and the gH-gradient (`NonemptyInterval.HasGHPartialDerivAt`, `ghPartialDeriv`, `ghGrad`, Definition 3.1), open-domain gH-partial differentiability `HasGHPartialDerivWithinAt`, Theorem 3.1 (`hasGHPartialDerivAt_iff`, `exists_hasGHPartialDerivAt_iff`, `hasGHPartialDerivWithinAt_iff`, `exists_hasGHPartialDerivWithinAt_iff`), and Proposition 3.1 (`hasGHPartialDerivAt_of_endpoint_partial_derivs`). |
| `Papers/arxiv_2509_07565/GHPartialExamples.lean` | Complete formal verification of Examples 3.1–3.6 across all four cases of Theorem 3.1 and non-differentiability failures, including the domain counterexample `example3_5_raw_not_valid_on_R2` and sharp open-domain repair for Example 3.5. |
| `Papers/arxiv_2509_07565/GHProduct.lean` | The gH-product `ghProd` of a real vector and an interval vector, Cases 1–2, $n = 2$ equivalence with `ghSub`, Notes 1–2, Remark 3.1, Proposition 3.2(i)–(iv), and Section 3.2 illustrative examples. |
| `Papers/arxiv_2509_07565.lean` | Root umbrella module exporting all five submodules. |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2509_07565`.

| Source Item (`Gradient.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2: Scalar multiplication $p \cdot \mathcal{K}$ on $\mathcal{I}(\mathbb{R})$ | `smulInterval` (`NonemptyInterval.smulReal`) |
| Section 2: Standard subtraction counterexample $[0, 1] - [0, 1] \ne 0$ | `standard_sub_self_ne_zero` |
| Section 2: Generalized Hukuhara difference $\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2$ | `ghSub`, `ghSub_spec`, `ghSub_self_eq_zero`, `ghSub_eq_min_max` |
| Section 2: Hausdorff distance $d_H(\mathcal{K}_1, \mathcal{K}_2)$ | `hausdorffDist`, `hausdorffDist_eq_max`, `tendsto_nonemptyInterval_iff` |
| Definition 2.1: Interval-valued function $\tilde{h} : \mathbb{R}^n \to \mathcal{I}(\mathbb{R})$ | `(Fin n → ℝ) → NonemptyInterval ℝ` |
| Definition 2.2: 1D gH-derivative $\tilde{h}'(x_0)$ on $(a, b)$ | `HasGHDerivAt` (`NonemptyInterval.HasGHDerivAt`), `hasGHDerivAt_iff_within_Ioo` |
| Proposition 2.1: $\nu(\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2) = \nu\mathcal{K}_1 \ominus_{gH} \nu\mathcal{K}_2$ | `smulInterval_ghSub` |
| Section 3.1 & Definition 3.1: gH-partial derivatives, one-sided gH-partial derivatives, and gH-gradient $\nabla_{gH} \tilde{h}(x)$ | `coordSlice`, `HasGHPartialDerivAt`, `HasGHPartialDerivWithinAt`, `HasRightGHPartialDerivAt`, `HasLeftGHPartialDerivAt`, `ghPartialDeriv`, `ghGradient` |
| Definition 3.2: Right and left complementary functions | `diffQuot`, `rightClusterSet`, `leftClusterSet`, `IsRightComplementary`, `IsLeftComplementary` |
| Cited 1D theorem (D. Qiu 2021, Theorem 2) | `hasGHDerivAt_iff` |
| Theorem 3.1: Four-case characterization of gH-partial derivatives | `hasGHPartialDerivAt_iff`, `exists_hasGHPartialDerivAt_iff`, `hasGHPartialDerivWithinAt_iff`, `exists_hasGHPartialDerivWithinAt_iff` |
| Proposition 3.1: Existence of gH-partial derivative from endpoint partial derivatives | `hasGHPartialDerivAt_of_endpoint_partial_derivs` |
| Example 3.1 (Case (i) of Theorem 3.1; endpoint partial derivatives fail to exist) | `example3_1_fun`, `example3_1_hasGHPartialDerivAt` |
| Example 3.2 (Non-existence when right and left intervals $[-6, 2]$ and $[-8, 0]$ differ) | `example3_2_fun`, `example3_2_not_hasGHPartialDerivAt` |
| Example 3.3 (`\label{example 3.2}`, Case (ii) of Theorem 3.1 with left complementarity) | `example3_3_fun`, `example3_3_hasGHPartialDerivAt` |
| Example 3.4 (Non-existence when equal left cluster sets $\{1, 2\}$ fail complementarity) | `example3_4_fun`, `example3_4_not_hasGHPartialDerivAt` |
| Example 3.5 (Case (iii) of Theorem 3.1; see `## Formalization Notes` for domain restriction) | `example3_5_raw_not_valid_on_R2`, `example3_5_domain`, `example3_5_fun`, `example3_5_hasGHPartialDerivAt` |
| Example 3.6 (Case (iv) of Theorem 3.1 with both right and left complementarity) | `example3_6_fun`, `example3_6_hasGHPartialDerivAt` |
| Section 3.2: Ghosh (2020) product vs. gH-product counterexample for $\nu = (1, -1)$ | `ghProd_self_pair_example`, `piDotInterval_fin2_one_neg_one` |
| Section 3.2: gH-product $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$ and endpoint formula | `ghProd`, `ghProd_eq_min_max`, `ghProd_fin2_one_neg_one` |
| Section 3.2, Cases 1 & 2 (endpoint dot-product ordering) | `ghProd_of_dotProduct_le`, `ghProd_of_dotProduct_ge` |
| Section 3.2, Notes 1 & 2 ($\nu \ge 0$ and $\nu \le 0$) | `ghProd_of_nonneg`, `ghProd_of_nonneg_eq_ghSub_zero`, `ghProd_of_nonpos`, `ghProd_of_nonpos_eq_zero_ghSub` |
| Remark 3.1 (Reduction to standard dot product for degenerate intervals) | `ghProd_pure` |
| Proposition 3.2(i): $\langle -\nu, \tilde{\mathcal{K}} \rangle_{gH} = -\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$ | `ghProd_neg` |
| Proposition 3.2(ii): $\langle \tilde{\lambda}\nu, \tilde{\mathcal{K}} \rangle_{gH} = \tilde{\lambda}\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$ | `ghProd_smul` |
| Proposition 3.2(iii): Non-additivity in general and sufficient same-order condition | `ghProd_not_additive`, `ghProd_add_of_same_order` |
| Proposition 3.2(iv): $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = 0 \iff \nu \perp k^L \land \nu \perp k^U$ | `ghProd_eq_zero_iff` |
| Example 3.7 (Non-additivity witness for Proposition 3.2(iii)) | `ghProd_nonadditive_example` |
| Example 3.8 (Additivity witness under same endpoint dot-product ordering) | `ghProd_additive_example` |
| Example 3.9 (Nonzero vector orthogonal to both endpoints yielding zero gH-product) | `ghProd_orthogonal_example` |
