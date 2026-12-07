# Formalization of *An elementary approach to integral inequalities involving higher order derivatives* (`arXiv:2509.14513v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the definitions, lemmas, main theorem, corollary, Sturm–Liouville theory, and all first- and second-order integral inequality examples from Bart Rosenzweig and Jonathan Stanfill, *An elementary approach to integral inequalities involving higher order derivatives* (`RS-Factorizations1D.tex`, `arXiv:2509.14513v1`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing Bart Rosenzweig and Jonathan Stanfill, *An elementary approach to integral inequalities involving higher order derivatives* (`RS-Factorizations1D.tex`, `arXiv:2509.14513v1`), along with compiling counterexamples and amended formulations.

### 1. Section 2, Eq. `(2.3)`: Binomial Index Shift in `(T^+ T f)(x)`

- **Compiled source statement**: After applying the general Leibniz rule to
  $$T^+ T f = \sum_{k=0}^n (-1)^k \frac{d^k}{dx^k} \left( a_k(x) \sum_{j=0}^n a_j(x) f^{(j)}(x) \right)$$
  and re-indexing the inner differentiation sum to $m \in \{j, \dots, j + k\}$, Eq. `(2.3)` writes
  $$(T^+ T f)(x) = \sum_{k=0}^n (-1)^k \sum_{j=0}^n \sum_{m=j}^{j+k} \binom{k}{m} [a_k(x) a_j(x)]^{(k - m + j)} f^{(m)}(x).$$
- **Note**: Under the index shift $m = j + r$ with $r \in \{0, \dots, k\}$, the Leibniz binomial coefficient is $\binom{k}{r} = \binom{k}{m - j}$, not $\binom{k}{m}$ (whenever $j > 0$ and $m > k$, $\binom{k}{m} = 0$ whereas $\binom{k}{m - j}$ is nonzero). Note that Eq. `(2.3)` is displayed only for motivation and is not used in the proof of Theorem 1.1.
- **Counterexample & repair (`Papers/arxiv-2509.14513/MainInequality.lean`)**:
  - `Papers.arxiv_2509_14513.exists_formalAdjointDiffOp_comp_diffOp_ne_unshifted_choose` constructs $n = 1$, $a_0(x) = 0$, $a_1(x) = 1$, and $f(x) = x^2$ on $(0, 1)$, where $(T^+ T f)(x) = -f''(x) = -2$ while the unshifted formula with $\binom{k}{m}$ evaluates to $0$ because $\binom{1}{2} = 0$.
  - `Papers.arxiv_2509_14513.formalAdjointDiffOp_comp_diffOp_eq` proves the corrected identity with $\binom{k}{m - j}$.

### 2. Section 4.1.1, Example 4.5, Eq. `(4.26)`: Missing Non-Oscillation Condition `1 - γ + (2 + μ - γ) ν > 0`

- **Compiled source statement**: Eq. `(4.26)` states that for all $\nu \in [0, \infty)$, $2 + \mu - \gamma > 0$, $a < b$ in $\mathbb{R}$, and $f \in C_0^\infty((a, b))$,
  $$\int_a^b d_{(a,b)}^\gamma(x) |f'(x)|^2\,dx \ge \frac{(1 - \gamma)^2 - (2 + \mu - \gamma)^2 \nu^2}{4} \int_a^b d_{(a,b)}^{\gamma - 2}(x) |f(x)|^2\,dx + \left(\frac{b - a}{2}\right)^{\gamma - \mu - 2} \frac{(2 + \mu - \gamma)^2}{4} \lambda_{\gamma, \mu, \nu, 1}^2 \int_a^b d_{(a,b)}^\mu(x) |f(x)|^2\,dx,$$
  where $\lambda_{\gamma, \mu, \nu, 1}$ is the first positive zero of
  $$G_{\gamma, \mu, \nu}(z) = (1 - \gamma) J_\nu(z) + (2 + \mu - \gamma) z J_\nu'(z) = \big(1 - \gamma + (2 + \mu - \gamma)\nu\big) J_\nu(z) - (2 + \mu - \gamma) z J_{\nu + 1}(z),$$
  and the text immediately following Eq. `(4.26)` adds that the first right-hand coefficient is positive for $0 \le \nu < |1 - \gamma| / (2 + \mu - \gamma)$.
- **Note**: For the symmetric half-interval solution $u_{\gamma, \mu, \nu}(x)$ in Example 4.5 to remain strictly positive on $(a, b)$ when $c^{1/2}$ is chosen via $\lambda_{\gamma, \mu, \nu, 1}$, the rescaled Bessel argument must stay strictly below $j_{\nu, 1}$ on $(0, (b - a)/2]$, which requires $0 < \lambda_{\gamma, \mu, \nu, 1} < j_{\nu, 1}$ and $G_{\gamma, \mu, \nu}(z) > 0$ on $(0, \lambda_{\gamma, \mu, \nu, 1})$. Because
  $$\lim_{z \to 0^+} (z / 2)^{-\nu} G_{\gamma, \mu, \nu}(z) = \frac{1 - \gamma + (2 + \mu - \gamma)\nu}{\Gamma(\nu + 1)},$$
  this holds if and only if the non-oscillation condition $1 - \gamma + (2 + \mu - \gamma)\nu > 0$ is satisfied (which holds automatically when $\gamma < 1$, or when $\gamma > 1$ and $\nu > (\gamma - 1)/(2 + \mu - \gamma)$, i.e., the regime where the first right-hand coefficient is negative). When $1 - \gamma + (2 + \mu - \gamma)\nu \le 0$ and $\gamma > 1$, $G_{\gamma, \mu, \nu}(z)$ is negative near $z = 0^+$, its first positive zero satisfies $\lambda_{\gamma, \mu, \nu, 1} > j_{\nu, 1}$, the half-interval solution $u_{\gamma, \mu, \nu}$ changes sign on $(a, b)$, and the resulting constant $\lambda_{\gamma, \mu, \nu, 1}^2$ is too large for Eq. `(4.26)` to hold.
- **Counterexample & repair (`Papers/arxiv-2509.14513/BoundaryDistBesselCounterexample.lean` and `Papers/arxiv-2509.14513/BoundaryDistBesselRefinements.lean`)**:
  - At $\gamma = 2$, $\mu = 1$, $\nu = 0$, $a = 0$, $b = 2$, all stated hypotheses of Eq. `(4.26)` and the positivity condition hold ($\nu = 0 \ge 0$, $2 + \mu - \gamma = 1 > 0$, $0 \le \nu < |1 - \gamma| / (2 + \mu - \gamma) = 1$), while $1 - \gamma + (2 + \mu - \gamma)\nu = -1 \le 0$.
  - `Papers.arxiv_2509_14513.three_lt_firstBesselRobinZero_two_one_zero` proves $\lambda_{2, 1, 0, 1} > 3$, and `Papers.arxiv_2509_14513.exists_counterexample_boundaryDist_bessel_ineq` constructs an explicit smooth compactly supported function $f \in C_0^\infty((0, 2))$ strictly violating Eq. `(4.26)`.
  - `Papers.arxiv_2509_14513.integral_boundaryDist_bessel_hardy_le` (and `integral_boundaryDist_bessel_hardy_le_testFunction`) proves the sharp amended inequality under the additional hypothesis `0 < 1 - γ + (2 + μ - γ) * ν`.

### 3. Minor Prose Typographical Notes

All displayed differential equations and integral inequalities outside the two items above hold verbatim; three minor typographical slips occur only in surrounding motivating prose in `RS-Factorizations1D.tex`:

1. **Example 4.2**: Writes $\sin(\pi \ln(x/a) \ln(b/a))$ without the division slash when substituting $\sqrt{c} = \pi / \ln(b/a)$ into $u(x) = x^{(1-\gamma)/2} \sin(\sqrt{c}\,\ln(x/a))$; the displayed Sturm–Liouville equation and inequality are unaffected.
2. **Example 4.3, Eq. `(4.6)`**: Writes $e_{j+1} = e^{e_k}$ with a mixed subscript $j$ for the recursion $e_{k+1} = e^{e_k}$.
3. **Example 4.6**: Writes $a_1(x) = [1/\ln(\eta/x)]$ and $a_0(x) = -[\ln(\eta/x)]^{1/2}(u_\eta'(x)/u_\eta(x))$ in prose, whereas the Sturm–Liouville weight in the displayed equation and inequality is $a_1(x)^2 = 1/\ln(\eta/x)$, corresponding to $a_1(x) = [\ln(\eta/x)]^{-1/2}$ and $a_0(x) = -[\ln(\eta/x)]^{-1/2}(u_\eta'(x)/u_\eta(x))$.

## Source & Attribution

- **Title**: *An elementary approach to integral inequalities involving higher order derivatives*
- **Author(s)**: Bart Rosenzweig, Jonathan Stanfill
- **Copyright**: Copyright © 2025 Bart Rosenzweig, Jonathan Stanfill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14513 (`arXiv:2509.14513v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, identities, inequalities, counterexamples, and amended statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2509_14513` and exported via `Papers/arxiv-2509.14513.lean`.

Two mathematical statement discrepancies in `arXiv:2509.14513v1` (in Section 2 Eq. `(2.3)` and Section 4.1.1 Eq. `(4.26)`) are documented in `## Formalization Notes`, accompanied by compiling counterexamples and sharp amended theorems.

## Module Map

| Module | Paper Coverage (`RS-Factorizations1D.tex`, `arXiv:2509.14513v1`) |
|:--- |:--- |
| [`Papers/arxiv-2509.14513.lean`](Papers/arxiv_2509_14513/) | Top-level umbrella re-exporting all eight formalization modules. |
| [`DerivativeIdentities.lean`](Papers/arxiv_2509_14513/DerivativeIdentities.lean) | Extended open intervals `(a, b) ⊆ ℝ` (`-∞ ≤ a < b ≤ ∞`), generalized Lucas coefficients `t_{n,k}` (Theorem 1.1, Remark 2.2), Herden's Leibniz-square identity (Lemma 2.2), and the product-derivative expansion of `2 f(x) f^{(n)}(x)` (Lemma 2.1). |
| [`MainInequality.lean`](Papers/arxiv_2509_14513/MainInequality.lean) | Differential operators `T` and `T^+` (Eq. `(2.1)`), Eq. `(2.3)` counterexample and repaired Leibniz expansion, formal adjoint `L²` identity (Eq. `(2.4)`), exact `L²` remainder formula, Theorem 1.1, Corollary 1.2, and `n = 1, 2` specializations. |
| [`SturmLiouville.lean`](Papers/arxiv_2509_14513/SturmLiouville.lean) | Section 3 Riccati and Sturm–Liouville reductions via the Cole–Hopf substitution `a_0 = -a_1 u'/u`, Hardy improving potentials (Definition 3.1, Liouville transform, perturbative improvements, positive/negative witnesses), `k`-dimensional Bessel pairs (Definition 3.2), and Subsection 3.2 antiderivative-weight method. |
| [`PowerLogExamples.lean`](Papers/arxiv_2509_14513/PowerLogExamples.lean) | Section 4.1 first-order power-weighted Hardy inequality (Example 4.1, Eq. `(1.1)`), finite-interval `π² / (log(b/a))²` refinement (Example 4.2), multi-term iterated-logarithm refinement (Example 4.3), and log-weighted Bessel-zero inequality (Example 4.6). |
| [`BesselZeroRefinements.lean`](Papers/arxiv_2509_14513/BesselZeroRefinements.lean) | Real-order Bessel positivity on `(0, j_{ν,1})`, Bessel-zero refinement of the power-weighted Hardy inequality on `(0, b)` (Example 4.4), and weak-derivative regularity extension (Remark 2.3). |
| [`BoundaryDistBesselRefinements.lean`](Papers/arxiv_2509_14513/BoundaryDistBesselRefinements.lean) | Distance-to-boundary function `d_{(a,b)}`, Robin-type Bessel function `G_{γ,μ,ν}` and first positive zero `λ_{γ,μ,ν,1}`, symmetric half-interval Sturm–Liouville solution, and sharp repaired distance-to-boundary Bessel refinement (Example 4.5, Eq. `(4.26)`). |
| [`BoundaryDistBesselCounterexample.lean`](Papers/arxiv_2509_14513/BoundaryDistBesselCounterexample.lean) | Lower bound `3 < λ_{2,1,0,1}` and smooth compactly supported counterexample on `(0, 2)` showing the necessity of the non-oscillation condition `1 - γ + (2 + μ - γ) ν > 0` in Eq. `(4.26)`. |
| [`TrigRellichExamples.lean`](Papers/arxiv_2509_14513/TrigRellichExamples.lean) | Cotangent, Pöschl–Teller `tan`–`cot`, hyperbolic `tanh`–`coth`, trigonometric weighted (with exact nonnegativity interval `[trigWeightedLowerBound, 0]`), and mixed power-trigonometric inequalities (Examples 4.7–4.11), plus power-weighted and classical Rellich inequalities and second-order trigonometric inequalities (Examples 4.12–4.13, Eq. `(1.2)`). |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2509_14513'
lake exe axioms --module 'Papers.arxiv_2509_14513'
```
