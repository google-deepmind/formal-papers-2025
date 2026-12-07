# Characterizations of Strongly Quasiconvex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Characterizations of Strongly Quasiconvex Functions** by Nicolas Hadjisavvas and Felipe Lara (`arXiv:2509.21580v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external pillar axioms.

## Formalization Notes

All original definitions, theorems, corollaries, remarks, and examples proved by Hadjisavvas and Lara in `arXiv:2509.21580v1` (Example 2 in Section 1, Theorem 3 in Section 2, and Theorems 4 and 6, Remarks 5 and 7, and Corollaries 8 and 9 in Section 3) hold as stated.

### 1. Quoted Vladimirov–Nesterov–Chekanov Lemma (Section 1, Lemma 1, `Had-Lara-2025.tex`, lines 154–168, `arXiv:2509.21580v1`)

In Section 1, the authors quote the auxiliary lemma of Vladimirov, Nesterov, and Chekanov (`[12, Lemma in page 22]`) as **Lemma 1** explicitly in order to explain why its published argument requires amendment (followed by Example 2 showing that the endpoint-restricted condition $g(u) \ge g(a)$ does not imply quasiconvexity of $g$). In the statement of Lemma 1 as printed on lines 154–168 of `Had-Lara-2025.tex` (`arXiv:2509.21580v1`):

1. Line 164 writes `for all \lambda \in ]0,a[` rather than $\lambda \in ]0, 1[$ in the conclusion $g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$ (for $a \ne 1$, $\lambda a$ leaves $[0, a]$ and $-\lambda(1 - \lambda)$ changes sign when $\lambda > 1$).
2. Line 163 states the differential inequality $g'(u)(u - v) \ge \kappa(\lvert u - v \rvert)\lvert u - v \rvert$ only for $u, v \in [0, a]$ satisfying $g(u) \ge g(a)$ rather than the pairwise comparison $g(u) \ge g(v)$ induced by equation `(2)`. Even when $a = 1$ (where $]0, a[ = ]0, 1[$), assuming `(3)` only for $g(u) \ge g(a)$ is insufficient to imply the integral inequality: on $[0, 1]$, taking $\kappa(t) = t$ and $g(t) = -t(1 - t)\bigl(\tfrac{1}{10} + 2(2t - 1)^2\bigr)$ satisfies $a > 0$, nonnegativity and integrability of $\kappa$, $\kappa(0) = 0$, $\kappa(1) = 1 \ne 0$, smoothness (hence absolute continuity) of $g$ with $g(0) = g(1) = 0$, and $g'(u)(u - v) = \tfrac{21}{10}\lvert u - v \rvert \ge \lvert u - v \rvert^2 = \kappa(\lvert u - v \rvert)\lvert u - v \rvert$ for every $u, v \in [0, 1]$ with $g(u) \ge g(1)$ (namely $u \in \{0, 1\}$), whereas at $\lambda = \tfrac{1}{2} \in (0, 1)$, $g(\lambda a) = -\tfrac{1}{40} > -\tfrac{1}{8} = -\lambda(1 - \lambda)\int_0^1 \kappa(t)\,dt$.

- **Counterexample in Lean**: `vnc_lemma_1_counterexample`, `not_vladimirov_nesterov_chekanov_lemma_printed`, and `not_vladimirov_nesterov_chekanov_lemma_printed_of_differentiableAt` in `Papers/arxiv_2509_21580/VncCounterexample.lean`.
- **Amended statement in Lean**: Replacing $g(u) \ge g(a)$ by $g(u) \ge g(v)$ (at points of differentiability of $g$) and $\lambda \in ]0, a[$ by $\lambda \in (0, 1)$ yields both quasiconvexity of $g$ on $[0, a]$ and $g(\lambda a) \le -\lambda(1 - \lambda)\int_0^a \kappa(t)\,dt$ for all $a > 0$, all nonnegative integrable $\kappa$ on $[0, a]$, and all absolutely continuous $g$ on $[0, a]$ with $g(0) = 0 \ge g(a)$, proved in `vladimirov_nesterov_chekanov_lemma` and `vladimirov_nesterov_chekanov_lemma_of_forall` in `Papers/arxiv_2509_21580/VncRepaired.lean`.

## Source & Attribution

- **Title**: Characterizations of Strongly Quasiconvex Functions
- **Authors**: Nicolas Hadjisavvas, Felipe Lara
- **Source**: https://arxiv.org/abs/2509.21580 (`arXiv:2509.21580v1`, submitted 2025-09-25)
- **Public-Domain Dedication / Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is dedicated to the public domain without warranties of any kind (see Section 4(b) of the CC0 1.0 Universal legal code).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2509_21580/` (including `Papers/arxiv_2509_21580/Umbrella.lean`, together with this `README.md`) are an AI-generated formalization adapted from `arXiv:2509.21580v1`. No endorsement by or affiliation with the original authors is implied.

## Mathematical Scope

Every definition, lemma, example, theorem, remark, and corollary of `arXiv:2509.21580v1` is formalized at full infinite-dimensional generality on arbitrary real normed spaces `[NormedAddCommGroup X] [NormedSpace ℝ X]`:

1. **Nonsmooth zeroth-order segment characterization (Theorem 4 & Remark 5)**:
   - Without any continuity or semicontinuity hypothesis, $\gamma$-strong quasiconvexity ($\gamma > 0$) on a convex set $C \subseteq X$ implies the quadratic decrease bound
     $$h(x) \le h(z) \implies h(z) \le h(y) - \frac{\gamma}{4}(1 - t^2)\lVert y - x \rVert^2 = h(y) - \frac{\gamma}{4}\bigl(\lVert y - x \rVert^2 - \lVert z - x \rVert^2\bigr)$$
     for all $x, y \in C$ and $z = x + t(y - x)$ with $0 < t \le 1$.
   - Conversely, when $h$ is continuous on closed line segments of $C$, this implication yields $(\gamma / 2)$-strong quasiconvexity on $C$.
2. **Nonsmooth first-order directional Dini characterization (Theorem 6 & Remark 7)**:
   - Using extended-real directional Dini derivatives $h'_-(y; v), h'_+(y; v) \in [-\infty, +\infty]$ (`EReal`) and Saks' recovery theorem (Theorem 3), on an open convex set $C \subseteq X$ with segment continuity, the zeroth-order segment inequality is equivalent to
     $$h(x) \le h(y) \implies h'_-(y; y - x) \ge \frac{\gamma}{2}\lVert y - x \rVert^2,$$
     with the forward implication requiring no continuity assumption, yielding $(\gamma)$-necessary and $(\gamma / 2)$-sufficient conditions for strong quasiconvexity.
3. **Gâteaux-differentiable characterization & sharpened quadratic growth (Corollaries 8 & 9)**:
   - For Gâteaux-differentiable functions on an open convex set $C \subseteq X$ (`GateauxDifferentiableOn ℝ h C`, which automatically entails segment continuity), strong quasiconvexity with modulus $\gamma > 0$ implies $\langle \nabla h(y), y - x \rangle \ge \frac{\gamma}{2}\lVert y - x \rVert^2$ whenever $h(x) \le h(y)$, and the converse holds with modulus $\gamma / 2$.
   - Without continuity or openness, any global minimizer $\overline{x} \in \mathrm{argmin}_C\, h$ of a $\gamma$-strongly quasiconvex function satisfies the improved quadratic growth bound $h(\overline{x}) + \frac{\gamma}{4}\lVert y - \overline{x} \rVert^2 \le h(y)$ for all $y \in C$.
4. **Vladimirov–Nesterov–Chekanov analysis (Section 1, Lemma 1 & Example 2)**:
   - Formalizes Example 2 refuting the intermediate quasiconvexity claim under $g(u) \ge g(a)$, provides a concrete counterexample showing that the unamended Lemma 1 statement in Section 1 also fails the integral conclusion under $g(u) \ge g(a)$ (see `## Formalization Notes`), and proves the repaired Vladimirov–Nesterov–Chekanov lemma under $g(u) \ge g(v)$ and $\lambda \in (0, 1)$ for arbitrary absolutely continuous functions $g$ and nonnegative Lebesgue-integrable $\kappa$ (`Papers/arxiv_2509_21580/VncRepaired.lean`).
5. **Infinite-dimensional non-convex benchmark**:
   - Verifies all main hypotheses and conclusions jointly on the non-convex smooth potential $h(x) = \lVert x \rVert^2 / (1 + \lVert x \rVert^2)$ on the open unit ball of $\ell^2(\mathbb{N}, \mathbb{R})$.

## Module Mapping

| Source section (`Had-Lara-2025.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| General foundations (Section 1 (1); Section 2 Dini derivatives, Theorem 3, (4), (5)) | `PaperLib/Analysis/Convex/StrongQuasiconvex.lean` | `upperDiniDeriv`, `Real.intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini`, `GateauxDifferentiableOn`, `StrictQuasiconvexOn`, `UniformQuasiconvexOn`, `StrongQuasiconvexOn`, `strongQuasiconvexOn_iff_segment`, `quasiconvexOn_iff_gateauxDeriv_nonneg` |
| Section 1 (Lemma 1 counterexamples & Example 2) | `Papers/arxiv_2509_21580/VncCounterexample.lean` | `vncExampleKappa`, `vncExampleG`, `vnc_example_2`, `vnc_lemma_1_counterexample`, `not_vladimirov_nesterov_chekanov_lemma_printed`, `not_vladimirov_nesterov_chekanov_lemma_printed_of_differentiableAt` |
| Section 1 (amended Lemma 1 & non-vacuity witness) | `Papers/arxiv_2509_21580/VncRepaired.lean` | `vladimirov_nesterov_chekanov_lemma`, `vladimirov_nesterov_chekanov_lemma_of_forall`, `vladimirov_nesterov_chekanov_lemma_witness` |
| Section 3 (Theorem 4, Remark 5, Corollary 9) | `Papers/arxiv_2509_21580/ZerothOrder.lean` | `norm_sq_sub_segment_norm_sq`, `StrongQuasiconvexOn.le_sub_of_le_on_segment`, `strongQuasiconvexOn_half_of_le_sub_on_segment`, `strongQuasiconvexOn_jumpStrongQuasiconvex_and_not_lowerSemicontinuousOn`, `StrongQuasiconvexOn.add_quarter_mul_norm_sq_le_of_isMinOn` |
| Section 2 & Section 3 (Theorem 6(a), Remark 7, $\ell^2$ witness) | `Papers/arxiv_2509_21580/FirstOrder.lean` | `saks_dini_recovery`, `le_sub_of_segment_le_upperDiniDeriv`, `le_lowerDiniDeriv_of_le_sub_on_segment`, `strictQuasiconvexOn_of_le_lowerDiniDeriv`, `le_sub_on_segment_of_le_lowerDiniDeriv`, `le_sub_on_segment_iff_le_lowerDiniDeriv`, `l2BoundedRationalPotential` |
| Section 1 ((1), (2)), Section 2 ((5)), & Section 3 (Theorem 6(b), Corollary 8, end-to-end $\ell^2$ summary) | `Papers/arxiv_2509_21580/Umbrella.lean` | `arrow_enthoven_gateaux`, `arrow_enthoven_fderiv`, `strongQuasiconvexOn_iff_segment_norm`, `StrongQuasiconvexOn.mul_norm_sq_le_lowerDiniDeriv`, `strongQuasiconvexOn_half_of_le_lowerDiniDeriv`, `StrongQuasiconvexOn.mul_norm_sq_le_gateauxDeriv_on`, `strongQuasiconvexOn_half_of_le_gateauxDeriv`, `StrongQuasiconvexOn.mul_norm_sq_le_fderiv_on`, `strongQuasiconvexOn_half_of_le_fderiv`, `l2BoundedRationalPotential_intended_domain_summary` |
