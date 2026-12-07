# Approximation of the Number of Nonunimodular Zeros of a Self-Reciprocal Polynomial

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dragan Stankov's *Approximation of the number of nonunimodular zeros of a self-reciprocal polynomial* (`arXiv:2509.01015`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximation of the number of nonunimodular zeros of a self-reciprocal polynomial*
- **Author(s)**: Dragan Stankov
- **Copyright**: Copyright © 2025 Dragan Stankov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01015 (`arXiv:2509.01015v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source covered**: All compiled mathematical definitions, lemmas, propositions, theorems, Boyd–Mossinghoff families, discriminant formulas, and exact examples in `ApproxMahlerCR.tex` (lines 1–881; inactive `\iffalse...\fi` blocks on lines 151–160 and 882–1433 are outside the compiled paper).
- **Main theorem**: `Papers.arxiv_2509_01015.hasLimitRatio_P23InvC` and `Papers.arxiv_2509_01015.limitRatio_P23InvC` establish unconditionally that for
  $$P^\times_{2,3}(x,y) = 1 + y + xy + xy^2 + xy^3 + x^2y^3 + x^2y^4,$$
  the ratio $C(P^\times_{2,3}(x, x^n))$ of nonunimodular zeros to degree converges to $\frac{1}{\pi}\arccos\frac{3}{4} \in (0.23, 0.231)$.
- **Section 3.2 exact specialization ($n = 60$)**: `Papers.arxiv_2509_01015.externalRootCount_specializePow_P23InvC_60`, `Papers.arxiv_2509_01015.internalRootCount_specializePow_P23InvC_60`, `Papers.arxiv_2509_01015.unimodularRootCount_specializePow_P23InvC_60`, and `Papers.arxiv_2509_01015.nonunimodularRatio_specializePow_P23InvC_60` prove unconditionally that the degree-$242$ polynomial $P^\times_{2,3}(x, x^{60})$ has $O = I = 28$, $U = 186$, and $C = 2 \cdot 28 / 242 \in (0.2314, 0.2315)$.
- **Boyd–Lawton limit and non-invariance under variable switching**: `Papers.arxiv_2509_01015.tendsto_mahlerMeasure_specializePow`, `Papers.arxiv_2509_01015.mahlerMeasure_switchVars`, `Papers.arxiv_2509_01015.limUnder_mahlerMeasure_specializePow_switchVars`, and `Papers.arxiv_2509_01015.mahlerMeasure_P23InvC` establish the Boyd–Lawton formula (2) and the invariance of bivariate Mahler measures under variable switching, whereas `Papers.arxiv_2509_01015.bmIntegral_P23C`, `Papers.arxiv_2509_01015.bmIntegral_P23C_bounds`, `Papers.arxiv_2509_01015.bmIntegral_P23InvC`, `Papers.arxiv_2509_01015.bmIntegral_P23InvC_eq_limitRatio`, and `Papers.arxiv_2509_01015.bmIntegral_P23C_ne_limitRatio_P23InvC` prove strictly that the Boyd–Mossinghoff integral / limit ratio changes between $P_{2,3}$ and $P^\times_{2,3}$.
- **Open conjecture, heuristic approximation, and numerical tables**: The Section 1 open conjecture (whether `HasLimitRatio P L` holds for arbitrary bivariate polynomials $P$) is explicitly left open by the paper; the heuristic ergodic decoupling step leading to the CAP numerical approximation (9) is formalized via its exact chain-rule, integral-split, asymptotic $P_x$-decay, degree-ratio, and formula-equivalence theorems (`circleLogDerivIntegral_specializePow_eq_add`, `tendsto_capXIntegral_zero`, `tendsto_two_mul_div_add_mul`, `capDoubleIntegral`, `capApproxY`, `capApproxX`); and the paper's Pari/GP script, timing comparisons, and floating-point rows of Table 1 accompany the proved exact analytic evaluations for $P_{2,3}$, $P^\times_{2,3}$, $P^\times_{3,1}$, and $P^\times_{3,2}$.

## Module Map

All declarations live inside `namespace Papers.arxiv_2509_01015` and are exported by `Papers/arxiv_2509_01015.lean`:

| Module | Contents |
| :--- | :--- |
| `RootCounts.lean` | Internal, unimodular, and external root counts $I(P)$, $U(P)$, $O(P)$; degree partition and multiplicativity; self-reciprocal symmetry $I(P) = O(P)$; nonunimodular ratio $C(P)$; bidirectional Pisot and Salem root-count characterizations and concrete witnesses (Section 1). |
| `BivariatePoly.lean` | Variable switching $P^\times(x,y) = P(y,x)$, specialization $P(x, x^n)$, `toPolyY`, `evalX`, `discY`, bivariate reciprocity, `HasLimitRatio`/`limitRatio`, and the target polynomial $P^\times_{2,3}$ (Sections 1 and 2.1). |
| `BoydMossinghoffFamilies.lean` | Boyd–Mossinghoff families $P_{a,b}, Q_{a,b}, R_{a,b}, S_{a,b,\varepsilon}, T$, Stankov's shifted family $P(k,m,x,y)$ and its partial derivatives, discrepancy witnesses for the two $P_{a,b}$ conventions, the Boyd–Lawton formula (2), and Mahler-measure invariance under variable switching (Sections 1, 2.1, 2.4, and 3). |
| `ApproximationMethods.lean` | Boyd–Mossinghoff integral (`bmDelta`, `bmIntegral`), MBM step-function quadrature (`bmIntegral_eq_mbmSum`), Cauchy's argument principle, separating-radius CAP identity (7) (with the line 385 counterexample), degree formula (8), specialization chain rule, CAP integral decomposition, and asymptotic vanishing of the $P_x$ addend (Sections 2.2–2.4). |
| `CAPAndComparison.lean` | CAP double-integral formulas (`capDoubleIntegral`, `capApproxY`, `capApproxX`), exact evaluation and numerical enclosures of `bmIntegral P23C` and `bmDelta P23C`, and strict comparison `bmIntegral P23C < arccos(3/4)/π` (Sections 2.2, 2.4, and 3). |
| `Envelope.lean` | Tangent-line coincidence, envelopes of one-parameter curve families (with explicit differentiability guards and corner-curve non-examples), Widder's envelope theorem (Ch. 4, Thm. 6), the unimodular trigonometric function $f_1(t, \alpha)$, and the envelopes $3 \pm 4\cos(t/2)$ and $-(1 + \cos^2(t/2))$ with their exact zeros (Section 3.1). |
| `ExternalRootLowerBound.lean` | Quantitative Rouché perturbation analysis constructing external roots of $P^\times_{2,3}(x, x^n)$ on the active sectors, yielding the asymptotic lower bound on $C(P^\times_{2,3}(x, x^n))$ and the certified lower bound $28 \le O(P^\times_{2,3}(x, x^{60}))$ (Sections 3.1 and 3.2). |
| `MainTheorem.lean` | Unimodular root lower bound via envelope sign changes, proof of the main theorem `hasLimitRatio_P23InvC` / `limitRatio_P23InvC`, numerical enclosure `0.23 < arccos(3/4)/π < 0.231`, and exact root counts ($O = I = 28$, $U = 186$, $C = 2 \cdot 28 / 242$) for $P^\times_{2,3}(x, x^{60})$ (Sections 1, 3.1, and 3.2). |
| `JumpPointDiscriminant.lean` | Conjugation and inversion symmetry on the unit circle, local constancy of $\nu(e(t))$ away from $\mathrm{disc}_y P = 0$, the Section 3.3 jump-point discriminant lemma (in both jump-point and root-branch forms), and Rouché root-detection helpers (Section 3.3). |
| `ExactDiscriminants.lean` | Exact $y$-discriminants of $P^\times_{2,3}$, $P^\times_{3,1}$, and $P^\times_{3,2}$ (including the three omitted-factor witnesses) and complete classification of their unimodular jump points (Section 3.3). |
| `ExactExamples.lean` | Exact Boyd–Mossinghoff / MBM integral evaluations, `arctan` formulas, and numerical enclosures for $P^\times_{2,3}$, $P^\times_{3,1}$, and $P^\times_{3,2}$, linking `bmIntegral P23InvC = limitRatio P23InvC` and `bmIntegral P23C ≠ limitRatio P23InvC` (Section 3.3). |

## Formalization Notes

### Literal Boyd–Mossinghoff $P_{a,b}$ vs. Stankov's Shifted Family $P(k,m,x,y)$

In `ApproxMahlerCR.tex` (Definition 1, line 305), the Boyd–Mossinghoff family $P_{a,b}(x, y)$ is printed as
$$P_{a,b}(x,y) = x^{\max(a-b,0)}\left(\sum_{j=0}^{a-1} x^j + \sum_{j=0}^{b-1} x^j\, y\right) + x^{\max(b-a,0)}\left(\sum_{j=0}^{a-1} x^j\right) y^2,$$
whereas the variable-switching examples on lines 328–333 and the CAP formulas on lines 455–456 use the shifted bivariate family
$$P(k,m,x,y) = \sum_{j=0}^{k-1} x^j + y \sum_{j=k-1}^{k+m-2} x^j + y^2 \sum_{j=k+m-2}^{2k+m-3} x^j,$$
obtained from the literal table formula by substituting $y \mapsto x^{a-1} y$ when $1 \le a \le b$. Both families are formalized (`Papers.arxiv_2509_01015.polyP` and `Papers.arxiv_2509_01015.polyPStankov`), linked by `Papers.arxiv_2509_01015.aeval_shift_polyP` and `Papers.arxiv_2509_01015.specializePow_polyPStankov_eq_polyP`. Their algebraic distinctness for $a = 2$ is witnessed by `Papers.arxiv_2509_01015.polyP_two_three_ne_polyPStankov_two_three`, `Papers.arxiv_2509_01015.switchVars_polyP_two_three_ne_P23Inv`, and `Papers.arxiv_2509_01015.switchVars_polyP_two_one_ne_polyP_one_three`, while the intended variable-switching identities hold for `polyPStankov` via `Papers.arxiv_2509_01015.switchVars_polyPStankov_two_three` and `Papers.arxiv_2509_01015.switchVars_polyPStankov_two_one_eq_polyP`.

### Extraneous $1/d$ Factor in the Display Zero-Count Formula (`ApproxMahlerCR.tex:385`)

In `ApproxMahlerCR.tex` (Section 2.4, line 385), the unnumbered display equation for the number $Z$ of zeros inside $|z| = r$ carries an extraneous factor $\frac{1}{d}$ before the logarithmic-derivative integral, whereas the numbered CAP identity (7) on line 391 ($C(P) = \frac{2}{d}\int_0^1 \dots$) has the right prefactor $\frac{2}{d}$ for $2Z / d$. The discrepancy on line 385 is witnessed by `Papers.arxiv_2509_01015.cap_line385_extra_inv_deg_counterexample` ($P(x) = x^2$, $r = 1/2$), and the exact zero-count and ratio formulas are proved in `Papers.arxiv_2509_01015.circleLogDerivIntegral_eq_card_roots_lt` and `Papers.arxiv_2509_01015.nonunimodularRatio_eq_capIntegral`.

### Non-Degeneracy Hypothesis in Lemma 1 (`ApproxMahlerCR.tex:848`)

In `ApproxMahlerCR.tex` (Section 3.3, Lemma 1, line 848), the paper states that at any jump point $t_0$ of $\nu(e(t))$ (the number of roots $y$ of $P(e(t), y) = 0$ with $|y| > 1$), the $y$-discriminant $\mathrm{disc}_y P$ vanishes at $e(t_0)$. Without ruling out degree drop in $y$ at $x = e(t_0)$, roots can escape to infinity as $t \to t_0$ and cause $\nu(e(t))$ to jump even when $\mathrm{disc}_y P(e(t_0)) \ne 0$: for example, $P(x, y) = (x + 1)^2 y^2 + x y + (x + 1)^2$ has $\mathrm{disc}_y P(x) = x^2 - 4(x + 1)^4$, which evaluates to $1 \ne 0$ at $x = -1 = e(1/2)$, while its leading $y$-coefficient $(x + 1)^2$ vanishes at $x = -1$. Accordingly, `Papers.arxiv_2509_01015.discY_eval_eq_zero_of_isJumpPoint` and its companion lemmas (`Papers.arxiv_2509_01015.eventually_externalRootCountAt_eq_of_discY_ne_zero`, `Papers.arxiv_2509_01015.externalRootCountAt_eq_on_Ioo_of_discY_ne_zero`, and `Papers.arxiv_2509_01015.discY_eval_eq_zero_of_root_branch_tendsto`) in `JumpPointDiscriminant.lean` include the explicit non-degeneracy hypothesis `hlc` that the leading $y$-coefficient of $P$ does not vanish at $e(t_0)$. This condition holds everywhere on the unit circle for all Section 3.3 examples ($P^\times_{2,3}$, $P^\times_{3,1}$, and $P^\times_{3,2}$), each of which has leading $y$-coefficient $x^2$.

### Omitted Trivial Polynomial Factors in Section 3.3 $y$-Discriminants (`ApproxMahlerCR.tex:861, 864, 871`)

In `ApproxMahlerCR.tex` (Section 3.3, lines 861, 864, and 871), the printed $y$-discriminants of $P^\times_{2,3}$, $P^\times_{3,1}$, and $P^\times_{3,2}$ omit trivial factors that vanish only at $x = 0$ or $x = 1$ and therefore do not introduce jump points on $\{e(t) : t \in (0, 1)\}$:
- Line 861 ($P^\times_{2,3}$): omits $-x^3$; witnessed by `Papers.arxiv_2509_01015.discY_P23Inv_ne_paper_formula` and repaired in `Papers.arxiv_2509_01015.discY_P23Inv`.
- Line 864 ($P^\times_{3,1}$): omits $x^2$; witnessed by `Papers.arxiv_2509_01015.discY_P31Inv_ne_paper_formula` and repaired in `Papers.arxiv_2509_01015.discY_P31Inv`.
- Line 871 ($P^\times_{3,2}$): omits $x^4(x - 1)^2$; witnessed by `Papers.arxiv_2509_01015.discY_P32Inv_ne_paper_formula` and repaired in `Papers.arxiv_2509_01015.discY_P32Inv`.

## Building

```bash
lake build
```
