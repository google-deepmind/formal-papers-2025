# Formalization of `arXiv:2512.15806v1` (Generalized Gregorian Quadrature)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gavin R. Putland, *"Generalized Gregorian quadrature, including
end-corrected weights for the midpoint rule"* (`arXiv:2512.15806v1`,
`midpoint.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generalized Gregorian quadrature, including end-corrected weights for the midpoint rule*
- **Author(s)**: Gavin R. Putland
- **Copyright**: Copyright © 2025 Gavin R. Putland (licensed under Creative Commons Attribution 4.0 International).
- **Source**: https://arxiv.org/abs/2512.15806 (`arXiv:2512.15806v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, algebraic systems, Euler–Maclaurin and
generating-function derivations, polynomial exactness and symmetry-boost theorems, error bounds,
superconvergence phenomena, and concrete quadrature/multistep families in Sections 1–4 of
`arXiv:2512.15806v1` under standard Lean axioms:

* **Erratum handled**: Printed eq. (4) (`\label{e-alpha}`, `midpoint.tex:176–180`) omits a
  leading minus sign on the right-hand side. We prove the literal counterexample
  (`integral_left_tail_poly_source_eq_four_counterexample`) and the corrected identity
  (`integral_left_tail_poly`), and complete the §2 existence proof (`exists_genQuad_exact_poly`)
  using the corrected sign; see [Formalization Notes](#formalization-notes).
* **Prose & numerical remarks**: Section 5 ("Conclusion") summarizes the recurrence system,
  symmetry boost, and error orders already formalized in the preceding sections. Section 6
  ("Acknowledgment") and spreadsheet/continued-fraction/floating-point remarks are non-theorem
  commentary; all exact rational weight tables, polynomial degree bounds, and quantitative
  refinement tests ($7t^6$ and $5t^4$ over $[0,1]$) are proved symbolically.

## Module Map

* [`Papers/arxiv_2512_15806.lean`](Papers/arxiv_2512_15806/) — Umbrella export module.
* [`Defs.lean`](Papers/arxiv_2512_15806/Defs.lean) — Rational and real generalized binomial helper `ratChoose`,
  lower-triangular forward-difference coefficients `diffCoeff` / `diffCoeffRat` (`e-bk`),
  falling-factorial integral representation `diffCoeff_eq_integral_choosePoly`, endpoint
  corrections `endCorrection` / `endCorrectionRat` (`e-ci`), invertible upper-triangular system
  `endCorrection_upper_triangular_iff`, forward-difference conversion
  `sum_endCorrection_eq_sum_diffCoeff_fwdDiff`, quadrature rules `genQuad` / `gregorianQuad`
  (`e-cd`), unified weights `gregorianWeight`, non-overlapping decomposition `genQuad_eq_nonoverlap`,
  and reversal/symmetry forms `genQuad_rev` (`e-cdswap`) and `genQuad_symm` (`e-cdsym`).
* [`Derivations.lean`](Papers/arxiv_2512_15806/Derivations.lean) — Interval splitting (`e-split`), repaired left-tail
  expansion `integral_left_tail_poly` (`e-alpha`) plus counterexample
  `integral_left_tail_poly_source_eq_four_counterexample`, right-tail expansion (`e-beta`),
  polynomial Euler–Maclaurin `integral_grid_eulerMaclaurin_poly` (`e-eulermac`), §2 existence
  proof `exists_genQuad_exact_poly`, §3 exponential test function and improper tail limits,
  formal `PowerSeries ℝ` generating-function identity `coeff_genFunLHS_eq_coeff_genFunRHS_iff`,
  analytic `O(x^{m+2})` / `O(s^{m+1})` expansions (`e-s`, `e-x`), and agreement of `α = β = 0`
  with `Quadrature.gregoryEndWeight` and `Quadrature.gregoryUnitRule`.
* [`ExactnessAndError.lean`](Papers/arxiv_2512_15806/ExactnessAndError.lean) — Universal degree-`m` polynomial exactness
  `gregorianQuad_poly_exact`, `β = α` symmetry boost `gregorianQuad_symm_even_poly_exact` and
  sharpness counterexamples (`not_exact_asym_succ`, `not_littleO_symm_even`), fixed-`n` and
  uniform-in-`n` Euler–Maclaurin $O(h^{m+2})$ convergence (`integral_sub_gregorianQuad_isBigO`,
  `abs_integral_sub_gregorianQuad_le_uniform`, `integral_fixed_sub_gregorianQuad_isBigO_atTop`),
  half-integer odd-`m` $O(h^{m+3})$ superconvergence (`diffCoeff_half_int_vanish`,
  `gregorianQuad_half_int_odd_poly_exact`, `integral_sub_gregorianQuad_half_int_odd_isBigO`), and
  negative-integer terminal-zero antisymmetry (`endCorrection_neg_int_symm`,
  `gregorianWeight_neg_int_trap_zero`).
* [`ValidationExamples.lean`](Papers/arxiv_2512_15806/ValidationExamples.lean) — §4.1 validation: canonical open
  Newton–Cotes rules `openNewtonCotesRule` on `Quadrature.UnitRule`, `α = 0` Table 1 corrections,
  Lacroix (`m = 2`) and `O(h^5)` (`m = 3`) rules, closed Newton–Cotes correspondence (`m = n` and
  even-`m` `n = m + 1`, odd-`m` failure at `n = m + 1`), trapezoidal/Simpson/3-8/Boole rules,
  `m = 1` composite-trapezoidal comparison, `α = 1` open Newton–Cotes rules (`m = 0..4`), and
  `α = -1` (`m = 2`) discretized corrected trapezoidal rule (`e-dctr`) and overshoot identity.
* [`MidpointAndAsymmetric.lean`](Papers/arxiv_2512_15806/MidpointAndAsymmetric.lean) — §4.2–§4.3: `α = 1/2`
  end-corrected midpoint rules (`m = 0..4`), equivalence of `m = 0` with
  `Quadrature.compositeMidpointSum`, `n = 3` overlap coincidence (`m = 3` vs `m = 2`),
  exactness/sharpness and $7t^6$ quantitative tests, `α = -1/2` discretized corrected midpoint
  rule and Simpson convex combination, higher half-integer odd-`m` rules (`α = -3/2, -5/2`),
  semi-open `α = 1/2, β = 0` (`m = 2, 3`) and $5t^4$ tests, backward Adams–Bashforth (`AB3`),
  and general forward Adams–Bashforth (`gregorianABLag`, `ab1`–`ab4`) and Adams–Moulton
  (`gregorianAMBeta`, `AM1`–`AM4`) order theorems via `LinearMultistep.IsConsistentOfOrder`.

## Canonical Shared Carriers Reused

* `Quadrature.choosePoly`, `Quadrature.gregoryCoeff`, `Quadrature.gregoryEndWeight`,
  `Quadrature.gregoryUnitRule` (`PaperLib.NumericalAnalysis.Quadrature.Gregory`)
* `Quadrature.UnitRule`, `Quadrature.interpolatoryUnitRule`, `Quadrature.closedNewtonCotesRule`
  (`PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation`)
* `Quadrature.compositeMidpointSum` (`PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint`)
* `Quadrature.simpsonAvg`, `Quadrature.simpsonThreeEighthsAvg`,
  `intervalIntegral.compositeTrapezoidal`
  (`PaperLib.NumericalAnalysis.Quadrature.Simpson`,
  `PaperLib.NumericalAnalysis.NewtonCotesRules.Basic`,
  `PaperLib.NumericalAnalysis.Approximation.Trapezoidal`)
* `Asymptotics.trapezoidal_euler_maclaurin_iteratedDeriv`, `Asymptotics.periodicBernoulli`
  (`PaperLib.Analysis.Asymptotics.EulerMaclaurin`)
* `LinearMultistep.adamsMethod`, `LinearMultistep.adamsBashforth`, `LinearMultistep.ab1`..`ab4`,
  `LinearMultistep.am2`, `LinearMultistep.IsConsistentOfOrder`, `LinearMultistep.IsZeroStable`
  (`PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams`)
* `fwdDiff` (`Mathlib.Algebra.Group.ForwardDiff`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_15806'
lake exe axioms --module 'Papers.arxiv_2512_15806'
```

## Formalization Notes

Statement discrepancy recorded against Gavin R. Putland, *"Generalized Gregorian quadrature,
including end-corrected weights for the midpoint rule"* (`arXiv:2512.15806v1`,
`midpoint.tex`):

### 1. Missing Leading Minus Sign in Printed Eq. (4) (`\label{e-alpha}`, `midpoint.tex:176–180`)

* **Printed claim (`midpoint.tex`, lines 176–180)**:
  $$\int_{-\alpha h}^{0} f(t)\,dt \;=\; h \sum_{k=0}^{m} \frac{(-\alpha)^{k+1}}{(k+1)!}\,h^k f^{(k)}(0).$$
* **Discrepancy**: Integrating the terminating Taylor polynomial
  $f(t) = \sum_{k=0}^{m} \frac{f^{(k)}(0)}{k!} t^k$ over $[-\alpha h, 0]$ evaluates the
  antiderivative $F(t) = \sum_{k=0}^{m} \frac{f^{(k)}(0)}{(k+1)!} t^{k+1}$ as
  $F(0) - F(-\alpha h) = -F(-\alpha h)$, which introduces a leading minus sign:
  $$\int_{-\alpha h}^{0} f(t)\,dt \;=\; -h \sum_{k=0}^{m} \frac{(-\alpha)^{k+1}}{(k+1)!}\,h^k f^{(k)}(0).$$
  For example, at $\alpha = 1$, $h = 1$, $m = 0$, and $f(t) = 1$, the left-hand integral is
  $\int_{-1}^{0} 1\,dt = +1$, whereas the printed right-hand side evaluates to
  $1 \cdot (-1)^1 / 1! = -1$.
* **Formal counterexample and repair (under standard Lean axioms)**:
  * Counterexample: `Papers.arxiv_2512_15806.integral_left_tail_poly_source_eq_four_counterexample`
    in [`Papers/arxiv_2512_15806/Derivations.lean`](Papers/arxiv_2512_15806/Derivations.lean).
  * Repaired identity: `Papers.arxiv_2512_15806.integral_left_tail_poly` in
    [`Papers/arxiv_2512_15806/Derivations.lean`](Papers/arxiv_2512_15806/Derivations.lean), used downstream in the
    existence proof `Papers.arxiv_2512_15806.exists_genQuad_exact_poly`. The paper's downstream
    existence argument in §2 is unaffected by this sign typo because all $f^{(k)}(0)$ coefficients
    are absorbed into the undetermined endpoint corrections $c_i$.
