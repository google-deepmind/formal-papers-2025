# Formalizing Zeta and L-Functions in Lean (`arXiv:2503.00959`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Title**: *Formalizing zeta and L-functions in Lean*
- **Authors**: David Loeffler, Michael Stoll
- **Source**: [`arXiv:2503.00959v4`](https://arxiv.org/abs/2503.00959) (*Annals of Formalized Mathematics*, Vol. 1, 2025, Art./ID `afm:15328`, starting page 43, DOI `https://doi.org/10.46298/afm.15328`; compiled manuscript `lean_zeta_func.tex`)
- **Version provenance**: `SOURCE_LICENSE.txt` (`arxiv_metadata.json` is not present in the staged source directory) records `arXiv ID: 2503.00959` without an explicit `vN` version suffix and identifies the staged source as the accepted *Annals of Formalized Mathematics* manuscript (`afm:15328`, accepted June 23, 2025; published June 25, 2025).

## Scope

All formalizable mathematical definitions, theorems, series and Euler-product formulas, analytic continuations, functional equations, equivalences, special-value identities, totalization limits, nonvanishing theorems, and arithmetic-progression theorems from Sections 1–6 of `lean_zeta_func.tex` are formalized and verified in Lean 4 using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and no unproven conjecture assumptions. The three Riemann hypothesis formulations (`_root_.RiemannHypothesis`, `Arxiv250300959.DirichletEtaRiemannHypothesis`, and `Arxiv250300959.NaiveRiemannHypothesis`) are formalized as `Prop` predicates and proved mutually equivalent (with explicit counterexamples demonstrating sharpness at $\mathrm{Re}(s) = 1$ and under `ζ(1) = 0` totalization). The remaining narrative bullets in Section 1.3 (literature comparison prose) and Section 7 (acknowledgements) contain no formal mathematical claims.

## Sections and Modules

| Paper Section (`lean_zeta_func.tex`) | Lean Module | Key Formalized Contents |
| --- | --- | --- |
| §1 (lines 70–127) | `Papers/arxiv_2503_00959/LSeriesTheory.lean` | Holomorphy and uniqueness of analytic continuation for `riemannZeta` and `DirichletCharacter.LFunction`, coprime Dirichlet series on $\mathrm{Re}(s) > 1$, Euler products for `riemannZeta` and `χ.LFunction`, functional equation and nonvanishing summary, Gomes–Kontorovich `DirichletEtaRiemannHypothesis ↔ _root_.RiemannHypothesis`, sharpness at $\mathrm{Re}(s) = 1$ |
| §2 (lines 129–182) | `Papers/arxiv_2503_00959/LSeriesTheory.lean` | `LSeries` insensitivity to `f 0`, equivalence with `ℕ+` sums, divergence zero convention, `↗` coercions, Dirichlet `LSeries` Euler products, Möbius inversion, twisted von Mangoldt logarithmic derivatives |
| §3 (lines 184–257) | `Papers/arxiv_2503_00959/FourierAndTheta.lean` | Uniform convergence of summable Fourier series, Poisson summation at $0$ (power-law decay and Schwartz), Gaussian integral $\sqrt{\pi}$, one- and two-variable Jacobi theta functional equations, Mellin transform $\pi^{-s}\Gamma(s)\zeta(2s)$, even/odd Hurwitz zeta series, analytic continuations, and functional equations, Dirichlet $L$-function decompositions, analytic continuations, and general/primitive completed functional equations, explicit `jacobiThetaWeakFEPair` and `HurwitzZeta.hurwitzOddFEPair` FE-pairs |
| §4 & Fn. 3 (lines 258–267) | `Papers/arxiv_2503_00959/SpecialValues.lean` | Fourier coefficients of `periodizedBernoulli k`, non-summability at $k = 1$, $\zeta(2) = \pi^2/6$, $\zeta(2k)$, $\zeta_\alpha(-k)$, $\zeta(-k)$ in terms of Bernoulli numbers (`k : ℕ`), Gregory–Leibniz and $L(\chi_4, 1) = \pi/4$, Dedekind class number formulas for $L(\chi_D, 1)$ in imaginary and real quadratic fields |
| §5 (lines 268–293) | `Papers/arxiv_2503_00959/TotalizationAndZetaOne.lean` | `NaiveRiemannHypothesis` pitfall and `ζ(1) = 0` counterexample, three-step construction of `riemannZeta`, repaired Haar `dt/t` integral for $\Lambda_0(s)$, $\zeta(1) = \frac{1}{2}(\gamma - \log 4\pi) \ne 0$, bounds $-0.985 < \mathrm{Re}(\zeta(1)) < -0.9729$, line 283 discrepancy counterexamples |
| §6 (lines 295–324) | `Papers/arxiv_2503_00959/PrimesInAP.lean` | Positivity of entire $L$-series extensions, quadratic $L(\chi, 1) \neq 0$ via $L(\chi, s)\zeta(s)$ and $\zeta(-2) = 0$, general nonvanishing on $\mathrm{Re}(s) \ge 1$, character orthogonality, restricted von Mangoldt logarithmic-derivative identity and continuous extension, Dirichlet's theorem on primes in arithmetic progressions, witnesses on `dirichletCharMod4`, $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{5})$, and `jacobiThetaWeakFEPair` |

## Formalization Notes

Formalized from `lean_zeta_func.tex` (`arXiv:2503.00959` — staged from the accepted *Annals of Formalized Mathematics* manuscript, Vol. 1, 2025, Art./ID `afm:15328`, starting page 43, DOI `10.46298/afm.15328`; `SOURCE_LICENSE.txt` records `arXiv ID: 2503.00959` without an explicit `vN` suffix and `arxiv_metadata.json` is absent).

### 1. Missing Haar Factor `1 / t` in Section 5 Integral for $\Lambda_0(s)$ (`lean_zeta_func.tex`, Section 5, line 283)

- **Source location**: `lean_zeta_func.tex`, Section 5 (*Pitfalls: totalizing functions*), numbered item 1, line 283:
  $$\Lambda_0(s) = \int_1^\infty \left(t^{s/2} + t^{(1-s)/2}\right) \frac{\theta(it) - 1}{2}\,\mathrm{d}t.$$
- **Note**: In comparison with the Mellin transform $\int_0^\infty t^{s/2 - 1} \frac{\theta(it) - 1}{2}\,\mathrm{d}t$ (Section 3.2, line 221, with exponent $s/2 - 1$ for $\mathrm{d}t$), the displayed integral on line 283 omits the Haar measure factor $1/t$ inside the integrand. Evaluating both sides at $s = 1$ gives $\mathrm{Re}(\Lambda_0(1)) = \mathrm{Re}(\zeta(1)) + 1 = \frac{1}{2}(\gamma - \log(4\pi)) + 1 < 0.0271$, whereas integrating $(t^{1/2} + 1)\frac{\theta(it) - 1}{2}\,\mathrm{d}t$ over $(1, \infty)$ yields a real value strictly above $\frac{2}{\pi} e^{-\pi} > 0.0275$.
- **Lean counterexamples**:
  - `Arxiv250300959.errata_line283_real_integral_ne` (`Papers/arxiv_2503_00959/TotalizationAndZetaOne.lean`): proves strictly `(completedRiemannZeta₀ 1).re < ∫ t in Set.Ioi 1, (t ^ (1 / 2 : ℝ) + 1) * (((jacobiTheta (Complex.I * t)).re - 1) / 2)`.
  - `Arxiv250300959.errata_line283_complex_integral_ne` (`Papers/arxiv_2503_00959/TotalizationAndZetaOne.lean`): proves `completedRiemannZeta₀ 1 ≠ ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ ((1 : ℂ) / 2) + (t : ℂ) ^ ((1 - (1 : ℂ)) / 2)) * ((jacobiTheta (Complex.I * t) - 1) / 2)`.
- **Formalized statement**: Restoring the Haar factor $1/t$ yields the valid identity for all $s \in \mathbb{C}$:
  $$\Lambda_0(s) = \int_1^\infty \left(t^{s/2 - 1} + t^{(1-s)/2 - 1}\right) \frac{\theta(it) - 1}{2}\,\mathrm{d}t,$$
  proved unconditionally in `Arxiv250300959.completedRiemannZeta0_integral_repaired` (`Papers/arxiv_2503_00959/TotalizationAndZetaOne.lean`).

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2503_00959'
```

## Source & Attribution

- **Title**: *Formalizing zeta and L-functions in Lean*
- **Authors / Creators**: David Loeffler and Michael Stoll
- **Copyright Notice**: Copyright © 2025 David Loeffler and Michael Stoll, retained under the Creative Commons Attribution 4.0 International License (from the publication metadata in `SOURCE_LICENSE.txt` and `lean_zeta_func.tex`).
- **Source**: [`https://arxiv.org/abs/2503.00959`](https://arxiv.org/abs/2503.00959) (`arXiv:2503.00959`, published in *Annals of Formalized Mathematics*, Vol. 1, 2025, Art./ID `afm:15328`, starting page 43, DOI `https://doi.org/10.46298/afm.15328`; staged accepted manuscript recorded without explicit `vN` suffix in `SOURCE_LICENSE.txt`).
- **License**: Creative Commons Attribution 4.0 International License (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided as-is without warranties of any kind (see Section 5, Disclaimer of Warranties and Limitation of Liability, of the CC BY 4.0 Legal Code).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2503_00959.lean`, `Papers/arxiv_2503_00959/*.lean`, and `Papers/arxiv_2503_00959/README.md`) is an AI-generated mathematical formalization adapted from the source article cited above.
- **Non-Endorsement Notice**: Adaptation and release under CC BY 4.0 does not imply that the original authors, licensors, or *Annals of Formalized Mathematics* endorse this formalization or its maintainers.

## Related formalizations

- **Original Lean/Isabelle/AFP formalization (David Loeffler, Michael Stoll)** — Original Lean/Isabelle/AFP formalization described in arXiv:2503.00959; this Lean 4 package is an independent AI-generated formalization from the paper.
