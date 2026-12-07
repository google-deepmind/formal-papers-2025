# Nonexistence of Global Weak Solutions of Klein–Gordon Equations with Gauge-Variant Semilinear Terms in FLRW Spacetimes (`arXiv:2505.18633v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and parameter-regime remarks of Makoto Nakamura and Takuma Yoshizumi, *"Nonexistence of global weak solutions of Klein-Gordon equations with gauge variant semilinear terms in Friedmann-Lemaître-Robertson-Walker spacetimes"* (`arXiv:2505.18633v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2505_18633` on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin n)`, `InnerProductSpace.Laplacian`, `MeasureTheory.volume`, `Real.smoothTransition`, and `TauCeti.Analysis.Distribution.DuBoisReymond`).

## Formalization Notes

1. **Remark 1.4 (`arXiv:2505.18633v1`, Section 1, p. 5)**:
   - **Note**: Remark 1.4 states that the critical exponent
     $$p_0 := \frac{n\{(n+1)(\sigma+1)+1\}}{n(n-1)(\sigma+1)+n-4}$$
     satisfies "$p_0 = 1$ if $\sigma = -1 + 2/n$". Substituting $\sigma = -1 + 2/n$ gives
     $$p_0 = \frac{n\{(n+1)(2/n)+1\}}{n(n-1)(2/n)+n-4} = \frac{3n+2}{3n-6},$$
     which is undefined at $n = 2$ and equals $11/3 \ne 1$ at $n = 3$. In Section 3 (equation `(B4)` and the following line, p. 11), the proof states "$p_0 = 1$ under `(B4)`", where `(B4)` is the condition $2 + n(1 + \sigma) = 0$, i.e., $\sigma = -1 - 2/n$. Thus $\sigma = -1 + 2/n$ in Remark 1.4 is a sign slip for $\sigma = -1 - 2/n$.
   - **Formal counterexample**: `Papers.arxiv_2505_18633.cor3CriticalExp_erratum_counterexample` in [`Corollaries.lean`](Papers/arxiv_2505_18633/Corollaries.lean) proves `cor3CriticalExp 3 (-1 + 2 / (3 : ℝ)) = 11 / 3 ∧ cor3CriticalExp 3 (-1 + 2 / (3 : ℝ)) ≠ 1`.
   - **Formalized statement**: `Papers.arxiv_2505_18633.cor3CriticalExp_at_subcrit_boundary` in [`Corollaries.lean`](Papers/arxiv_2505_18633/Corollaries.lean) proves `cor3CriticalExp n (-1 - 2 / (n : ℝ)) = 1` for every spatial dimension $n \ge 1$.
2. **Remark 3.2 (`arXiv:2505.18633v1`, Section 3, lines 1391–1396)**:
   - **Note**: In the expanding de Sitter case ($H > 0$, $\sigma = -1$), Remark 3.2 writes
     $$\mathrm{II}'_R = \left(r_0 + \frac{c}{a_0 H}\right)^n \frac{a_0^n e^{nHR}(1 - e^{-nHR/2})}{nH},$$
     omitting the unit-ball volume $\omega_n$, replacing $a(t)^{n/2} = a_0^{n/2} e^{nHt/2}$ by $a_0^n e^{nHt}$, and stating equality instead of bounding $r_0 \le r(t) \le r_0 + c/(a_0 H)$. Integrating $\omega_n \int_{R/2}^R (\min\{R, r(t)\})^n a_0^{n/2} e^{nHt/2}\,dt$ for $R \ge 2(r_0 + c/(a_0 H))$ yields the two-sided estimate
     $$\omega_n r_0^n \frac{2 a_0^{n/2} e^{nHR/2}(1 - e^{-nHR/4})}{nH} \le \mathrm{II}'_R \le
       \omega_n \left(r_0 + \frac{c}{a_0 H}\right)^n \frac{2 a_0^{n/2} e^{nHR/2}(1 - e^{-nHR/4})}{nH},$$
     from which the stated blow-up limit $\lim_{R \to \infty} R^{-2} (\mathrm{II}'_R)^{1/p'} = +\infty$ holds identically.
   - **Formalized statement**: `Papers.arxiv_2505_18633.deSitter_expanding_obstruction` in [`Corollaries.lean`](Papers/arxiv_2505_18633/Corollaries.lean) proves both the exact two-sided estimate and the blow-up limit.

## Source & Attribution

- **Title**: Nonexistence of global weak solutions of Klein-Gordon equations with gauge variant semilinear terms in Friedmann-Lemaître-Robertson-Walker spacetimes
- **Authors**: Makoto Nakamura, Takuma Yoshizumi
- **Archive Identifier**: `arXiv:2505.18633v1` (https://arxiv.org/abs/2505.18633)
- **Copyright**: Copyright (c) 2025 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties as stated in the CC BY 4.0 legal code.
- **Adaptation Notice**: Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4 (`Papers.arxiv_2505_18633`); no endorsement by the original authors is implied.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | Equations `(Cauchy-0)`, `(Eq-KGLambda)`, `(Def-M)`, `(Cauchy)`, Definition 1.1 (`Weak-Sol-Psi`), `(Def-r)`, `(Def-w0-w1)`, `(Def-b-S)`, `(R-Def-T_0)`, `(Def-a)`, `(M-FLRW)`, `(Def-T1)`, `(p0)` | [`Defs.lean`](Papers/arxiv_2505_18633/Defs.lean) | `curvedMassSq`, `liouville_transformation`, `charRadius`, `IsWeakGlobalSolution`, `IsWeakGlobalNLKGSolution`, `HasFinitePropagationSpeed`, `nlkgCoeffB`, `initialDataThreshold`, `flrwScale`, `flrwCurvedMassSq`, `flrwSignChangeTime`, `cor3CriticalExp` |
| Section 1 | Theorem 1.2 | [`MainTheorem.lean`](Papers/arxiv_2505_18633/MainTheorem.lean) | `nonexistence_global_weak_nlkg_solution` |
| Section 1 & Section 3 | Corollary 1.3, Remark 1.4, Remark 1.5, Remark 3.2 | [`Corollaries.lean`](Papers/arxiv_2505_18633/Corollaries.lean) | `cor3_nonexistence_case1`, `cor3_nonexistence_case2`, `cor3_nonexistence_case3`, `cor3_nonexistence_flrw`, `cor3_minkowski_nonvacuous`, `cor3CriticalExp_bounds_and_limits`, `cor3CriticalExp_at_subcrit_boundary`, `cor3CriticalExp_erratum_counterexample`, `cor3_threshold_weaker_than_jmp2025`, `deSitter_curvedMass_characterization`, `deSitter_expanding_obstruction`, `deSitter_contracting_obstruction` |
| Section 2 (Proof of Theorem 1.2) | Lemma 2.1, `(Cauchy-w)`, spatial mass bound $w(t) \ge w_0$ | [`OdeComparison.lean`](Papers/arxiv_2505_18633/OdeComparison.lean) | `ode_positivity_comparison_ae_Ico`, `ode_positivity_comparison_ae`, `ode_positivity_comparison`, `ode_positivity_comparison_Ico`, `ae_spatial_mass_ge_initial` |
| Section 2 | Bump functions `(Blow-Up-500)`–`(Def-Eta-R)`, $C_0^2$ regularity `(Blow-Up-1000-C)`, derivative/Laplacian bounds `(Blow-Up-1000-t)`–`(Blow-Up-1000-x)` | [`TestFunctions.lean`](Papers/arxiv_2505_18633/TestFunctions.lean) | `timeCutoff`, `spaceCutoff`, `scaledSpacetimeCutoffPow`, `compactScaledSpacetimeCutoffPow`, `contDiff_scaledSpacetimeCutoffPow`, `exists_bound_deriv2_t_scaledSpacetimeCutoffPow`, `exists_bound_laplacian_scaledSpacetimeCutoffPow` |
| Section 2 | Identity `(Proof-Thm-2-1000)`, Hölder estimates `(Proof-Thm-2-2000)`–`(Proof-Thm-2-3000)`, dominated convergence `(Proof-Thm-2-4000)`, vanishing `(Proof-Thm-2-5000)` | [`MainTheorem.lean`](Papers/arxiv_2505_18633/MainTheorem.lean) | `weak_nlkg_test_identity`, `ae_eq_zero_of_weak_nlkg_solution`, `nonexistence_global_weak_nlkg_solution` |
| Section 3 (Proof of Corollary 1.3) | Lemma 3.1, regime elimination `(Proof-Cor-3-1000)`, sign-change identity `(Def-T1)`, characteristic radius formulas `(r)` | [`FlrwScale.lean`](Papers/arxiv_2505_18633/FlrwScale.lean) | `flrwScale_deriv_div`, `curvedMassSqReal_flrwScale`, `flrwCurvedMassSq_cases`, `flrw_t0_infinite_iff`, `flrw_regime_elimination`, `flrw_regime_classification`, `flrwCurvedMassSq_sign_change`, `charRadius_flrwScale` |
| Section 3 | Asymptotics of $\mathrm{II}'_R$ and $\mathrm{III}'_R$, threshold finiteness $S < \infty$, exponent reductions `(A1)–(A6)` and `(B1)–(B6)` | [`FlrwAsymptotics.lean`](Papers/arxiv_2505_18633/FlrwAsymptotics.lean) | `FlrwAsymptoticConditions`, `flrw_case1_satisfies`, `flrw_case2_satisfies`, `cor3_case3_exponent_equiv`, `flrw_case3_satisfies` |

## Notes

- See `## Formalization Notes` for notes on Remark 1.4 (`arXiv:2505.18633v1`, Section 1, boundary value $\sigma = -1 - 2/n$ at which $p_0 = 1$, with formal counterexample and repaired identity) and Remark 3.2 (`arXiv:2505.18633v1`, Section 3, exact two-sided estimate for $\mathrm{II}'_R$ in expanding de Sitter spacetime).
