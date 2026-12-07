# Formalization of `arXiv:2507.21940v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all definitions, lemmas, propositions, theorems, corollaries, and motivating examples from Néstor Jara and Claudio A. Gallegos, *"The interplay of $\mu$-dichotomy, bounded growth, and spectral properties via growth rate comparisons"* (`arXiv:2507.21940v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in Néstor Jara and Claudio A. Gallegos, *"The interplay of $\mu$-dichotomy, bounded growth, and spectral properties via growth rate comparisons"* (`arXiv:2507.21940v1`, `manuscript.tex`), together with their repairs and compiling Lean 4 counterexamples.

### 1. Discrete polynomial growth rate formula (`manuscript.tex`, Section 2.1, line 285)

- **Source statement**: Section 2.1 defines the discrete polynomial growth rate $p : \mathbb{Z} \to \mathbb{R}^+$ by $p(n) = n^{\mathrm{sgn}(n)}$ for $n \neq 0$ and $p(0) = 1$.
- **Note**: For $n < 0$, $n^{\mathrm{sgn}(n)} = n^{-1} < 0$; for example, $p(-3) = (-3)^{-1} = -1/3 < 0$. Thus $p$ fails to take values in $\mathbb{R}^+ = (0, +\infty)$, is not non-decreasing on $\mathbb{Z}$, and does not satisfy $\lim_{n \to -\infty} p(n) = 0$.
- **Repair & Lean verification**: Replacing $n^{\mathrm{sgn}(n)}$ with $|n|^{\mathrm{sgn}(n)}$ (that is, $p(n) = n$ for $n > 0$, $p(0) = 1$, and $p(n) = (-n)^{-1}$ for $n < 0$) yields a genuine two-sided discrete growth rate (`discretePolyZRate` and `isTwoSidedDiscreteGrowthRate_discretePolyZRate` in `Papers/arxiv_2507_21940/GrowthRates.lean`). The literal printed formula has a counterexample formalized in `printedDiscretePolyZRate_neg_three` and `not_isTwoSidedDiscreteGrowthRate_printedDiscretePolyZRate` (`Papers/arxiv_2507_21940/Errata.lean`).

### 2. Second ratio inequality in Remark 4.3 (`manuscript.tex`, Section 4, line 830)

- **Source statement**: Remark 4.3 states that $\mu$ is weakly faster than $\omega$ ($\mu \succ \omega$) if and only if there exists $0 < m < 1$ such that $m \cdot \frac{\omega(t)}{\omega(s)} \le \frac{\mu(t)}{\mu(s)}$ for all $t \ge s$, or equivalently
  $$m \cdot \frac{\mu(s)}{\omega(s)} \le \frac{\mu(t)}{\omega(s)}, \qquad \forall\, t \ge s.$$
- **Note**: The right-hand side is printed with denominator $\omega(s)$ rather than $\omega(t)$. Since $\omega(s) > 0$, the printed inequality reduces to $m \cdot \mu(s) \le \mu(t)$ for all $t \ge s$, which holds automatically for every growth rate $\mu$ (with any $m \in (0, 1)$, as $\mu$ is non-decreasing) regardless of $\omega$.
- **Repair & Lean verification**: Replacing $\omega(s)$ on the right-hand side by $\omega(t)$ gives the valid characterization $m \cdot \frac{\mu(s)}{\omega(s)} \le \frac{\mu(t)}{\omega(t)}$ (`isDiscreteWeaklyFaster_iff_exists_ratio_le` and `isContWeaklyFaster_iff_exists_ratio_le` in `Papers/arxiv_2507_21940/WeakComparisons.lean`). Counterexamples showing that the printed inequality can hold (with $m = 1/2$) while $\mu \not\succ \omega$ are proved in `not_isDiscreteWeaklyFaster_of_printed_ratio_le` (`Papers/arxiv_2507_21940/WeakComparisons.lean`, using `(discretePolyZRate, discreteExpZRate)`) and `not_isContWeaklyFaster_of_printed_ratio_le` (`Papers/arxiv_2507_21940/Errata.lean`, using `(Real.exp, contQuadExpRate)`).

### 3. Equivalence of $\omega \precdot \mu$ and $\mu \succdot \omega$ (`manuscript.tex`, Section 5, line 1099)

- **Source statement**: Following Definition 5.1, the text remarks that the equivalence $\omega \precdot \mu \iff \mu \succdot \omega$ does not hold because the parameters $(\alpha, \widetilde{\alpha})$ are selected in different orders.
- **Note**: For all positive functions $\mu, \omega$ (and in particular all discrete and continuous growth rates), $\omega \precdot \mu \iff \mu \succdot \omega$ holds unconditionally. Given a witness $(M, \alpha_0)$ for a single negative exponent (such as $-1$), raising both sides of $(\mu(k)/\mu(n))^{\alpha_0} \le M (\omega(k)/\omega(n))^{-1}$ to any positive power $c > 0$ rescales both exponents simultaneously.
- **Repair & Lean verification**: Proved in `isDiscreteAlmostSlower_iff_almostFaster` and `isContAlmostSlower_iff_almostFaster` (`Papers/arxiv_2507_21940/OrderRelations.lean`) and specialized to growth rates in `discrete_almostSlower_iff_almostFaster_on_growthRates` and `cont_almostSlower_iff_almostFaster_on_growthRates` (`Papers/arxiv_2507_21940/Errata.lean`).

### 4. Spectral-gap count, ordering, and projector invariance in Theorem 5.8(ii)(b)–(e) (`manuscript.tex`, Section 5, lines 1232–1235)

- **Source statement**: Theorem 5.8(ii) asserts that if $\mu \approx \omega$, then $\Sigma_{\mu\mathrm{D}}(A)$ and $\Sigma_{\omega\mathrm{D}}(A)$ have the same number of spectral gaps (item (b)), an order-preserving correspondence between spectral gaps (item (c)), identical associated invariant projectors on corresponding gaps (item (d)), and consequentially the same number of spectral intervals (item (e)).
- **Note**: While $\mu \approx \omega$ preserves endpoint membership $\pm\infty \in \Sigma_{\mu\mathrm{D}}(A)$ (item (a), proved in `SpectralEquivalence.lean`), items (b)–(d) (and consequentially item (e)) fail for general $\mu \approx \omega$. Let $\mu(k) = e^k$ and let $\omega(k) = \exp(S(k))$, where $S(0) = 0$ and $S(k+1) - S(k) = r(k)$ takes value $1$ on $(-\infty, 0] \cup \bigcup_{m \ge 0} [2^{2m}, 2^{2m+1})$ and $2$ on $\bigcup_{m \ge 0} [2^{2m+1}, 2^{2m+2})$. Then $e^{k-n} \le \omega(k)/\omega(n) \le e^{2(k-n)}$ for all $k \ge n$, so $\mu \approx \omega$. For the invertible diagonal difference equation $x(k+1) = \mathrm{diag}(e^{r(k)}, e^{2r(k)}) x(k)$ on $\mathbb{R}^2$:
  - $\Sigma_{\omega\mathrm{D}}(A) = \{1, 2\}$, so $\rho_{\omega\mathrm{D}}(A)$ has **three** spectral gaps $[-\infty, 1)$, $(1, 2)$, and $(2, +\infty]$ (and two spectral intervals), with non-trivial rank-$1$ projector $(x, y) \mapsto (x, 0)$ on $(1, 2)$;
  - $\Sigma_{\mu\mathrm{D}}(A) = [1, 4]$, so $\rho_{\mu\mathrm{D}}(A)$ has only **two** spectral gaps $[-\infty, 1)$ and $(4, +\infty]$ (and one spectral interval), and every resolvent projector is either $0$ or $\mathrm{Id}$.
- **Repair & Lean verification**: The counterexample is formalized in `exists_discreteEquiv_gap_count_and_projector_counterexample` (`Papers/arxiv_2507_21940/Errata.lean`). Under the stronger hypothesis of positive-power rescaling $\omega = \mu^\theta$ ($\theta > 0$), all finite spectral gaps and invariant projectors correspond bijectively via $\gamma \mapsto \theta\gamma$ (`hasDiscreteZMuDichotomyWith_rpow_iff`, `discreteZFiniteResolvent_rpow_iff`, and `discreteZResolventProj_rpow` in `Papers/arxiv_2507_21940/SpectralEquivalence.lean`).

## Source & Attribution

- **Title**: *The interplay of $\mu$-dichotomy, bounded growth, and spectral properties via growth rate comparisons*
- **Author(s)**: Néstor Jara, Claudio A. Gallegos
- **Copyright**: Copyright © 2025 Néstor Jara, Claudio A. Gallegos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.21940 (`arXiv:2507.21940v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Discrete-time results are formalized for invertible two-sided evolution operators $\Phi : \mathbb{Z} \times \mathbb{Z} \to \mathcal{B}(E)$ on arbitrary real normed spaces $E$, and continuous-time results for invertible whole-line evolution operators $\Phi : \mathbb{R} \times \mathbb{R} \to \mathcal{B}(E)$ (including propagators of linear ODEs $\dot{x} = A(t)x$); finite-dimensionality (`[FiniteDimensional ℝ E]`) is assumed only where required by the Spectral Theorem (Section 2.2, Theorem 2.8).
- **Source discrepancies**: Four mathematical discrepancies in `arXiv:2507.21940v1` (`manuscript.tex`) are documented with compiling Lean 4 counterexamples and adjusted formulations in `## Formalization Notes` and [`Papers/arxiv_2507_21940/Errata.lean`](Papers/arxiv_2507_21940/Errata.lean).
- **Figures**: The illustrative plot `growthrates.png` (`manuscript.tex:597-601`) depicts the four canonical growth rates $p$, $\exp$, $q$, and $c$, whose strict comparison hierarchy $p \ll \exp \ll q \ll c$ is formally proved in [`Papers/arxiv_2507_21940/GrowthComparisons.lean`](Papers/arxiv_2507_21940/GrowthComparisons.lean).

## Module Map

### General Nonautonomous Dynamics Foundations (`PaperLib`)

- `PaperLib/Dynamics/NonautonomousDichotomy/TwoSidedDiscrete.lean`: two-sided discrete growth rates on $\mathbb{Z}$, invertible discrete evolution operators, invariant projectors, uniform $\mu$-dichotomy, uniqueness of invariant projectors, and dynamical stable/unstable subspaces.
- `PaperLib/Dynamics/NonautonomousDichotomy/DiscreteSpectrum.lean`: $(\mu, \gamma)$-weighted discrete evolution operators, discrete $\mu$-bounded growth, extended dichotomy spectrum $\Sigma_{\mu\mathrm{D}}(\Phi) \subseteq [-\infty, +\infty]$, topological openness of the resolvent set, local constancy of resolvent projectors, and the finite-dimensional discrete extended spectral decomposition theorem.

### Paper Formalization (`Papers/arxiv_2507_21940/`)

- [`Papers/arxiv_2507_21940.lean`](Papers/arxiv_2507_21940/): top-level umbrella module exporting all paper modules.
- [`Papers/arxiv_2507_21940/GrowthRates.lean`](Papers/arxiv_2507_21940/GrowthRates.lean): discrete and continuous growth rates (Definition 2.1), canonical growth rates ($p$, $\exp$, $q$, $c$), continuous uniform $\mu$-dichotomy (Definition 2.2), $(\mu, \gamma)$-shifted evolution families (Remark 2.4, eq. (2.7)), extended continuous spectrum $\Sigma_{\mu\mathrm{D}}(\Phi) \subseteq [-\infty, +\infty]$ (Remark 2.5, Definition 2.6), and continuous $\mu$-bounded growth (Definition 2.7).
- [`Papers/arxiv_2507_21940/ContSpectrum.lean`](Papers/arxiv_2507_21940/ContSpectrum.lean): continuous-time dynamical subspaces, uniqueness and local constancy of invariant projectors, and the finite-dimensional continuous extended spectral theorem (Section 2.2, Theorem 2.8).
- [`Papers/arxiv_2507_21940/GrowthComparisons.lean`](Papers/arxiv_2507_21940/GrowthComparisons.lean): strong growth-rate comparisons $\mu \gg \omega$ and $\omega \ll \mu$ (Definition 3.1, Lemma 3.2), the strict chain $p \ll \exp \ll q \ll c$ (Examples 3.3–3.5, Remark 3.6), and Barreira–Valls strong $\mu$-dichotomy equivalences (Remark 3.12).
- [`Papers/arxiv_2507_21940/SpectralDuality.lean`](Papers/arxiv_2507_21940/SpectralDuality.lean): $(\mu, \gamma)$-weighted discrete step correspondence (eqs. (2.5)–(2.6)), slower-rate spectral collapse $\Sigma_{\omega\mathrm{D}} \subseteq \{-\infty, +\infty\}$ (Theorem 3.7, Corollary 3.8), and faster-rate spectral concentration $\Sigma_{\mu\mathrm{D}} = \{0\}$ (Theorem 3.10, Corollary 3.11).
- [`Papers/arxiv_2507_21940/MotivatingExamples.lean`](Papers/arxiv_2507_21940/MotivatingExamples.lean): all discrete-time and continuous-time motivating examples from Sections 1 and 3, together with generic scalar-evolution spectral and dichotomy criteria.
- [`Papers/arxiv_2507_21940/WeakComparisons.lean`](Papers/arxiv_2507_21940/WeakComparisons.lean): weak growth-rate comparisons $\mu \succ \omega$ and $\omega \prec \mu$ (Definition 4.1, Example 4.2, Remark 4.3) and one-sided and bilateral spectral shrinking toward $0$ (Theorems 4.4 and 4.5).
- [`Papers/arxiv_2507_21940/OrderRelations.lean`](Papers/arxiv_2507_21940/OrderRelations.lean): non-antisymmetry of $\prec$, almost-faster and almost-slower relations $\succdot$ and $\precdot$ (Definition 5.1, Lemma 5.2), equivalence relations $\sim$ and $\approx$ (Definition 5.3), quotients $\mathcal{G}/\sim$ and $\mathcal{G}/\approx$, piecewise examples, Proposition 5.4, and strict order $\lll$ (Corollary 5.6).
- [`Papers/arxiv_2507_21940/EquivDichotomy.lean`](Papers/arxiv_2507_21940/EquivDichotomy.lean): transfer and $\approx$-invariance of $\mu$-dichotomy, $\mu$-bounded growth, and strong $\mu$-dichotomy under $\lll$ and $\approx$, and converse duality.
- [`Papers/arxiv_2507_21940/SpectralEquivalence.lean`](Papers/arxiv_2507_21940/SpectralEquivalence.lean): uniqueness along $\lll$-chains in $\mathcal{G}/\approx$ and its failure in $\mathcal{G}/\sim$ (Theorem 5.7), equality of extended spectra and canonical projectors under $\mu \sim \omega$ (Theorem 5.8(i)), endpoint invariance $\pm\infty \in \Sigma_{\mu\mathrm{D}}$ under $\mu \approx \omega$ (Theorem 5.8(ii)(a)), and positive-power rescaling $\omega = \mu^\theta$ ($\theta > 0$).
- [`Papers/arxiv_2507_21940/Errata.lean`](Papers/arxiv_2507_21940/Errata.lean): compiling counterexamples and adjusted formulations for the four source discrepancies in `arXiv:2507.21940v1`.
