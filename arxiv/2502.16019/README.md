# A Generalisation of Ville's Inequality to Monotonic Lower Bounds and Thresholds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wouter M. Koolen, Muriel Felipe Pérez-Ortiz, and Tyron Lardy, *"A Generalisation of Ville's Inequality to Monotonic Lower Bounds and Thresholds"* (`arXiv:2502.16019v1`).

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips identified while formalizing Wouter M. Koolen, Muriel Felipe Pérez-Ortiz, and Tyron Lardy, *"A Generalisation of Ville's Inequality to Monotonic Lower Bounds and Thresholds"* (`arXiv:2502.16019v1`, `main.tex`).

### 1. Initial Expectation Range in Theorem 2.1(b)

- **Source location**: `main.tex`, Section 2, Theorem 2.1(b) (line 288).
- **Source statement**:
  > For any $m \in [-f(n), g(n)]$ there is a martingale $(M_n)_{n \ge 0}$ bounded below by $M \ge -f$ and with $\mathbb{E}[M_0] = m$ such that (4) holds with equality.
- **Note**: The interval endpoints $[-f(n), g(n)]$ carry an unbound variable $n$ rather than evaluating at time $0$, whereas part (a) (line 275) and the proof in Section 2.1 (line 302) specify $\mathbb{E}[M_0] \in [-f(0), g(0)]$. Any integrable process $(M_k)_{k \ge 0}$ on a probability space satisfying $M_k \ge -f(k)$ almost surely at $k = 0$ necessarily obeys $\mathbb{E}[M_0] \ge -f(0)$. When $f$ strictly increases from $0$ to $1$, $[-f(n), g(n)]$ contains values strictly below $-f(0)$ for $n \ge 1$ that cannot be realized as $\mathbb{E}[M_0]$.
- **Lean formalization**:
  - `Papers.arxiv_2502_16019.not_exists_martingale_initial_expectation_lt_neg_floor_zero` and `Papers.arxiv_2502_16019.not_exists_martingale_linear_floor_neg_one` (`Papers/arxiv_2502_16019/VilleMonotonic.lean`) prove that no integrable process bounded below by $-f$ can satisfy $\mathbb{E}[M_0] < -f(0)$ (instantiated explicitly for $f(k) = k$, $g(k) = 1$, $n = 1$, and $m = -1 \in [-f(1), g(1)]$).
  - `Papers.arxiv_2502_16019.ville_monotonic_tight` and `Papers.arxiv_2502_16019.ville_monotonic_main` (`Papers/arxiv_2502_16019/VilleMonotonic.lean`) state and prove tightness on the exact admissible range $m \in [-f(0), g(0)]$.

### 2. Constant Factor in the Remainder $R(\tau)$ / $R(n)$ (Lemmas B.1, B.4, and B.7)

- **Source location**: `main.tex`, Appendix B, Lemma B.1 (lines 686–708), Lemma B.4 (lines 771–789), and Lemma B.7 (lines 958–976).
- **Source statement**: The residual function $R(\tau)$ in Lemmas B.4 and B.7 (and $R(n) = R(\tau(n))$ in Lemma B.1) is displayed with $\sqrt{\frac{\tau}{\tau + 2\sqrt{2}}}$ in both factors:
  $$R_{\mathrm{printed}}(\tau) = \frac{\tau \left(1 - \sqrt{\frac{\tau}{\tau + 2\sqrt{2}} \frac{1}{\ln(1 + \sqrt{2}\tau)}}\right)}{\frac{1}{2\ln(1 + \sqrt{2}\tau)}\left[(1+\sqrt{2}\tau)\{2\ln(1+\sqrt{2}\tau)-1\} + \ln(1+\sqrt{2}\tau) + 1\right]\sqrt{\frac{\tau}{\tau + 2\sqrt{2}}}},$$
  and the text states that $\tau \mapsto R(\tau)$ and $n \mapsto R(n)$ are increasing.
- **Note**: Evaluating the tangent-line remainder $\frac{\tau - \ell(\xi)}{\ell'(\xi)}$ at $\xi = \sqrt{2\ln(1 + \sqrt{2}\tau)}$ gives $\ell(\xi) = \frac{(\sqrt{2}\tau)^{3/2}}{\xi \sqrt{1 + \sqrt{2}\tau}} = \tau \sqrt{\frac{\tau}{\tau + 1/\sqrt{2}} \frac{1}{\ln(1 + \sqrt{2}\tau)}}$ and $\sqrt{\frac{e^{\xi^2/2}-1}{e^{\xi^2/2}}} = \sqrt{\frac{\tau}{\tau + 1/\sqrt{2}}}$, so the radical is $\sqrt{\frac{\tau}{\tau + 1/\sqrt{2}}}$ rather than $\sqrt{\frac{\tau}{\tau + 2\sqrt{2}}}$. While the printed expression remains a valid upper bound ($R(\tau) < R_{\mathrm{printed}}(\tau) \le 1/\sqrt{2}$ for all $\tau > 0$), replacing $1/\sqrt{2}$ by $2\sqrt{2}$ destroys monotonicity: for $\tau_1 = 1 < \tau_2 = 2$ (and for $\delta = 3/5$ at $n = 0$ versus $n = 15$), $R_{\mathrm{printed}}$ decreases instead of increasing.
- **Lean formalization**:
  - `Papers.arxiv_2502_16019.invertRemainder` and `Papers.arxiv_2502_16019.explicit_lil_remainder` (`Papers/arxiv_2502_16019/PotentialInversion.lean`, `Papers/arxiv_2502_16019/LILRemainder.lean`) define the exact tangent remainder with $\tau + 1/\sqrt{2}$ and prove strict monotonicity (`strictMonoOn_invertRemainder_Ioi`, `strictMono_explicit_lil_remainder`), the uniform upper bound $< 1/\sqrt{2}$, and the stated asymptotic equivalences.
  - `Papers.arxiv_2502_16019.not_monotoneOn_printedInvertRemainder_Ioi` and `Papers.arxiv_2502_16019.not_monotone_explicit_lil_printed_remainder` prove that the printed formula fails to be monotone, while `Papers.arxiv_2502_16019.abs_le_printed_of_erfPotential_integral_le` and `Papers.arxiv_2502_16019.explicit_lil_printed_of_gaussianReal` confirm that the numerical upper bound using $R_{\mathrm{printed}}$ still holds.

### 3. Positivity Condition on $\delta$ in Lemmas 4.1, B.1, and B.3

- **Source location**: `main.tex`, Section 4, Lemma 4.1 (line 544); Appendix B, Lemma B.1 (lines 665–666) and Lemma B.3 (line 739).
- **Source statement**: Each hypothesis states *"as long as $\delta \le 3/5$, with probability larger than $1 - \delta$, ..."* without explicitly writing $0 < \delta$ (whereas Section 1 specifies $\delta \in (0, 1]$ and $\delta' = -\ln(1 - \delta)$ requires $\delta > 0$ for $\delta' > 0$).
- **Note**: For $\delta \le 0$, $1 - \delta \ge 1$, so no event $E$ on a probability space can have probability strictly greater than $1 - \delta$ ($P(E) \le 1 \le 1 - \delta$).
- **Lean formalization**:
  - `Papers.arxiv_2502_16019.not_one_sub_lt_measureReal_of_nonpos`, `Papers.arxiv_2502_16019.not_lil_gaussianReal_of_nonpos_delta`, and `Papers.arxiv_2502_16019.not_forall_le_three_fifths_lil_gaussianReal` (`Papers/arxiv_2502_16019/IteratedLogarithm.lean`) prove that on any probability space (and concretely for the i.i.d. standard normal sequence on `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)`), `1 - δ < P.real E` fails for every $\delta \le 0$, giving a counterexample to the unguarded $\forall \delta \le 3/5$ quantification across Lemmas 4.1, B.1, and B.3.
  - All finite-time LIL theorems (`implicit_lil_*`, `explicit_lil_*`, `simpler_lil_*` in `Papers/arxiv_2502_16019/IteratedLogarithm.lean`) explicitly include $0 < \delta$ alongside $\delta \le 3/5$ (or $\delta \le 1 - e^{-1}$).

### 4. Typographical Slips in Intermediate Proof Displays

The following typographical slips occur inside proof text in `main.tex` without affecting the validity of the proved lemmas:

1. **Lemma B.5 proof (Section B.2.1, lines 912–914)**: The proof text writes $u'(0) = 3/c$ instead of $u'(0) = 3/d$ and omits a $+$ sign in $u(x) \ge e/d + 3x/d$. Formalized cleanly in `Papers/arxiv_2502_16019/LILThreshold.lean` (`lilThreshold_ge_lilFloor`, `monotoneOn_lilThreshold_Ici`, `integral_Ioi_deriv_lilFloor_div_eq`).
2. **Lemma B.6 proof (Section B.3.1, lines 1025 and 1036)**: The hyperbolic-secant inequality omits the square in $\mathrm{sech}(w)$ (for $\mathrm{sech}^2(w)$) and omits the factor $1/2$ in $\exp(-v(x)w^2)$ (for $\exp(-v(x)w^2/2)$). Formalized with the exact exponents in `Papers/arxiv_2502_16019/PotentialLowerBound.lean` (`potentialLowerBound_le_erfPotential_integral`).
3. **Lemma B.7 proof (Section B.3.2, lines 1107–1108)**: The numerator in the specialized tangent bound writes $\sqrt{2\ln(1 + \sqrt{2}\tau)} - \ell(\sqrt{2\ln(1 + \sqrt{2}\tau)})$ in place of $\tau - \ell(\sqrt{2\ln(1 + \sqrt{2}\tau)})$. Formalized with the exact numerator in `Papers/arxiv_2502_16019/PotentialInversion.lean` (`tangent_remainder_eq_invertRemainder`).

## Source & Attribution

- **Title**: *A Generalisation of Ville's Inequality to Monotonic Lower Bounds and Thresholds*
- **Author(s)**: Wouter M. Koolen, Muriel Felipe Pérez-Ortiz, Tyron Lardy
- **Copyright**: Copyright © 2025 Wouter M. Koolen, Muriel Felipe Pérez-Ortiz, Tyron Lardy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.16019 (`arXiv:2502.16019v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Classic Ville's inequality states that a non-negative discrete-time supermartingale $(M_n)_{n \ge 0}$ exceeds a constant threshold $C > 0$ with probability at most $\mathbb{E}[M_0] / C$. Koolen, Pérez-Ortiz, and Lardy generalize both the constant lower bound $0$ and the constant threshold $C$ to arbitrary non-decreasing sequences $f, g : \mathbb{N} \to \mathbb{R}$ satisfying $-f(0) < g(0)$.

1. **Monotonic Ville Inequality and Tightness (Sections 1–2)**:
   For any discrete-time supermartingale $(M_n)_{n \ge 0}$ satisfying $M_n \ge -f(n)$ almost surely for all $n \ge 0$ and $\mathbb{E}[M_0] \in [-f(0), g(0)]$,
   $$\mathbb{P}(\exists n \ge 0,\, M_n \ge g(n)) \le 1 - \frac{g(0) - \mathbb{E}[M_0]}{g(0) + f(0)} \prod_{n=1}^\infty \frac{g(n) + f(n-1)}{g(n) + f(n)}.$$
   The proof constructs the auxiliary non-negative supermartingale $K_n = 1 - \frac{g(n) - M_n}{g(n) + f(n)} s(n)$ weighted by the infinite-product survival probabilities $s(n)$ of a two-point "floor-hugger" martingale on $\mathbb{N} \to \mathrm{Bool}$. Conversely, for every $m \in [-f(0), g(0)]$, an explicit mixture of the floor-hugger martingale starting at $-f(0)$ and a constant martingale at $g(0)$ achieves equality. Setting $f \equiv 0$ and $g \equiv C$ recovers classic Ville's inequality.

2. **Continuous Integral Relaxation and Exp-Concave Dampeners (Section 3 & Appendix A)**:
   When $f, g : \mathbb{R}_+ \to \mathbb{R}_+$ are monotone with $f$ differentiable on $[0, \infty)$ and $-f(0) < g(0)$, the discrete infinite product is bounded below by $\exp\!\left(-\int_0^\infty \frac{f'(t)}{g(t) + f(t)}\,\mathrm{d}t\right)$, which is invariant under increasing bijective reparametrizations of time. Taking $g(t) = -1 / h'(f(t)) - f(t)$ for a $1$-exp-concave dampener $h$ ($e^{-h}$ concave, $\lim_{\xi \to \infty} h(\xi) = 0$) evaluates the integral in closed form to $h(0)$, covering quadratic thresholds ($h(\xi) = (a(a\xi + b))^{-1}$), polynomial dampeners ($h(\xi) = (a\xi + b)^{1-c} / (a(c-1))$), and logarithmic dampeners ($h(\xi) = \ln(a\xi + b)^{1-c}$). Conversely, linear growth $g(t) \le c f(t)$ for diverging $f$ forces the survival factor to vanish and yields the trivial bound $1$.

3. **Improper Gaussian Mixture Supermartingale and Finite-Time LIL (Section 4 & Appendix B)**:
   Mixing exponential likelihood ratios against the improper prior $\frac{e^{-\eta^2 / 2}}{|\eta|}\,\mathrm{d}\eta$ yields a supermartingale for conditionally $1$-sub-Gaussian sequences (and a martingale for i.i.d. $\mathcal{N}(0,1)$ sequences) that rewrites via Feynman's differentiation-under-the-integral-sign trick as
   $$M_n = I\!\left(\frac{S_n}{\sqrt{n+1}}\right) - \frac{\ln(1+n)}{\sqrt{2\pi}}, \qquad I(x) = \int_0^x e^{u^2/2} \operatorname{erf}\!\left(\frac{u}{\sqrt{2}}\right)\mathrm{d}u \ge 0.$$
   Applying the monotonic Ville inequality with $f(n) = \frac{\ln(1+n)}{\sqrt{2\pi}}$ and $g(n) = u(f(n)) - f(n)$ where $u(x) = \frac{1}{\delta'}(e+x)\ln^2(e+x)$, and inverting $I(x) \le \tau$ via the convex hyperbolic lower bound $\ell(x) = \sqrt{(e^{x^2/2}-1)^3 / (x^2 e^{x^2/2})}$, establishes both explicit and simplified finite-time laws of the iterated logarithm (as well as their $\kappa$-scaled variants).

## Formalization Scope

- Every theorem, lemma, corollary, and example in `main.tex` (`arXiv:2502.16019v1`) is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- All declarations in `Papers/arxiv_2502_16019/` are scoped inside `namespace Papers.arxiv_2502_16019` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability, measure-theory, martingale, convexity, and special-function interfaces (`MeasureTheory.Supermartingale`, `MeasureTheory.Martingale`, `MeasureTheory.Filtration`, `ProbabilityTheory.Measure.infinitePi`, `ProbabilityTheory.gaussianReal`, `Real.erf`, `PaperLib.Statistics.Sequential.Ville`).
- Minor typographical and quantifier discrepancies in the source preprint are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

| Module | Source Reference | Key Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2502_16019.lean`](Papers/arxiv_2502_16019/) | Full paper | Top-level module re-exporting all 10 formalization modules |
| [`VilleMonotonic.lean`](Papers/arxiv_2502_16019/VilleMonotonic.lean) | Sections 1–2 (Theorems 1.1 & 2.1, Lemma 2.2, Corollary 2.3) | Classic Ville's inequality, floor-hugger jump probabilities & survival factors, auxiliary supermartingale $K_n$, monotonic Ville upper bound, recovery of classic Ville, and floor-hugger tightness |
| [`ContinuousBound.lean`](Papers/arxiv_2502_16019/ContinuousBound.lean) | Section 3 (Corollary 3.1, Examples 3.2 & 3.3) | Continuous integral bound, time-reparametrization invariance, quadratic threshold calibration, and linear-growth trivialization counterexample |
| [`ExpConcaveDampeners.lean`](Papers/arxiv_2502_16019/ExpConcaveDampeners.lean) | Appendix A (Example A.1) | $1$-exp-concavity characterization, induced threshold $g(t) = -1/h'(f(t)) - f(t)$, and polynomial & logarithmic dampener families |
| [`ErfPotential.lean`](Papers/arxiv_2502_16019/ErfPotential.lean) | Section 4 & Appendix B (potential $I(x)$) | Error-function potential $I(x)$ and centered partial sums $S_n$ |
| [`GaussianRewrite.lean`](Papers/arxiv_2502_16019/GaussianRewrite.lean) | Section 4 & Appendix B (Lemma B.2, Section B.1, $\kappa$-scaling) | Improper Gaussian mixture process, Feynman's trick rewrite $M_n = I(S_n/\sqrt{n+1}) - \ln(1+n)/\sqrt{2\pi}$, sub-Gaussian supermartingale & Gaussian martingale proofs, and $\kappa$-prior scaling |
| [`LILThreshold.lean`](Papers/arxiv_2502_16019/LILThreshold.lean) | Appendix B (Lemma B.5) | Monotonicity, dominance $g \ge f$, and closed-form integral $\int_0^\infty \frac{f'(x)}{f(x)+g(x)}\,\mathrm{d}x = d$ for the LIL floor/threshold pair |
| [`PotentialLowerBound.lean`](Papers/arxiv_2502_16019/PotentialLowerBound.lean) | Appendix B (Lemma B.6, Section B.3.1) | Hyperbolic-secant integral representation of $I(x)$, pointwise lower bound $I(x) \ge \ell(x)$, and strict convexity of $\ell$ |
| [`PotentialInversion.lean`](Papers/arxiv_2502_16019/PotentialInversion.lean) | Appendix B (Lemmas B.4 & B.7) | Convex tangent inversion of $\ell(x) \le \tau$ and $I(x) \le \tau$, exact remainder $R(\tau)$ vs. printed remainder, monotonicity, and large-$\tau$ asymptotics |
| [`LILRemainder.lean`](Papers/arxiv_2502_16019/LILRemainder.lean) | Appendix B (Lemma B.1) | Explicit finite-time LIL remainder $R(n)$, uniform bound $R(n) < 1/\sqrt{2}$, strict monotonicity, asymptotic equivalence, and counterexample to monotonicity of the printed formula |
| [`IteratedLogarithm.lean`](Papers/arxiv_2502_16019/IteratedLogarithm.lean) | Section 4 (Lemma 4.1) & Appendix B (Lemmas B.1 & B.3, $\kappa$-scaling) | Implicit, explicit, simplified, and $\kappa$-scaled finite-time laws of the iterated logarithm for sub-Gaussian and Gaussian sequences |

## Building

```bash
lake build
```
