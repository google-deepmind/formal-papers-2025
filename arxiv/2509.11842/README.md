# More Solutions to the Decoration Transformation (`arXiv:2509.11842v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *More solutions to the decoration transformation* by Erdal Catak and
Mustafa Mullahasanoglu (`arXiv:2509.11842v1`).

## Source & Attribution

- **Title**: *More solutions to the decoration transformation*
- **Author(s)**: Erdal Catak, Mustafa Mullahasanoglu
- **Copyright**: Copyright © 2025 Erdal Catak, Mustafa Mullahasanoglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11842 (`arXiv:2509.11842v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Section 2 and all three integrable
lattice spin model solutions in Section 2.1 (Hyperbolic solution), Section 2.2 (Trigonometric
solution), and Section 2.3 (Rational solution) of `main.tex`
(`arXiv:2509.11842v1`).

### Expository & Notational Scope Notes

- **Expository gauge-theory and lattice commentary**: Physical remarks in Sections 1 and 3 on
  $SU(2)/SU(4)/SU(6)$ dualities, Kagome lattice construction, and physical interpretations are
  background commentary rather than formal mathematical theorems.
- **Section 2.3 Footnote 1 (`\gamma_h` lens limit remark)**: Footnote 1 sketches a heuristic
  $r \to \infty$ dimensional reduction of the lens hyperbolic gamma function; it is not invoked in
  any derivation in Section 2.3, and the stated period pair lies outside the
  $\mathrm{Im}(\omega_1 / \omega_2) > 0$ convergence domain of `PaperLib.EllipticGamma.hyperbolicGamma`.
- **Source notation shorthands**: In `main.tex`, Eq. (2.11) and
  Eq. (2.20) write $W_{\alpha, \beta}$ as shorthand for $W_{\alpha_i, \beta_i}$ (with discrete
  spin variables $(v_i, v_0)$ matching $(m_i, m_0)$), Eqs. (2.14) and (2.23) write
  $\mathcal{R}(\alpha, \beta)$ for $\mathcal{R}((\alpha_1, \beta_1), (\alpha_2, \beta_2))$, and
  Eq. (2.13) line 194 has the minor typographic omission `\alpha_2{-1}` for `\alpha_2^{-1}`.

## Module Map

### Paper Modules (`Papers/arxiv_2509_11842/`)

- `Papers/arxiv_2509_11842/DecorationDefs.lean`: `IsDecorationSolution`,
  `IsContinuousDecorationSolution`, congruence and symmetry lemmas, and Gaussian witness.
- `Papers/arxiv_2509_11842/HyperbolicSolution.lean`: Section 2.1 (`hyperbolicBoltzmann`,
  `hyperbolicParams`, `hyperbolicSelfInteraction`, `hyperbolicFactor`, `hyperbolicContour`,
  `hyperbolic_reflection`, `hyperbolic_integrand_eq`, `hyperbolic_rhs_eq`,
  `hyperbolic_decorationSolution`, `hyperbolic_decorationSolution_real`, and joint witnesses).
- `Papers/arxiv_2509_11842/TrigonometricSolution.lean`: Section 2.2 (`trigPair`, `trigBoltzmann`,
  `trigParamsA`, `trigParamsU`, `trigSelfInteraction`, `trigFactor`, `trigContour`, `trigComp`,
  `trig_integrand_eq`, `trig_rhs_eq`, `trig_decorationSolution`,
  `trig_decorationSolution_unitCircle`, and joint witnesses).
- `Papers/arxiv_2509_11842/RationalSolution.lean`: Section 2.3 (`ratBoltzmann`, `ratParamsA`,
  `ratParamsU`, `ratSelfInteraction`, `ratFactor`, `ratContour`, `rat_complexPairGamma_neg_right`,
  `rat_complexPairGamma_reflection`, `rat_integrand_eq`, `rat_rhs_eq`, `rat_decorationSolution`,
  `rat_decorationSolution_swap`, and joint witnesses).

### Shared `PaperLib` Modules

- `PaperLib/Analysis/EllipticGamma/HyperbolicGamma.lean`: `PaperLib.EllipticGamma.bernoulliTwoTwo`,
  `PaperLib.EllipticGamma.hyperbolicGamma`, `PaperLib.EllipticGamma.hyperbolicGammaPM`, reflection, shift, and
  scaling laws (standard Lean axioms).
- `PaperLib/Analysis/EllipticGamma/HyperbolicBetaIntegral.lean`: hyperbolic Askey–Wilson
  integrand/RHS, scaling laws, joint non-vacuity, decay sharpness counterexample, and
  `EllipticGamma.hyperbolicAskeyWilson_integral`.
- `PaperLib/Analysis/QCalculus/TrigonometricBetaIntegral.lean`: $S^2 \times S^1$ trigonometric
  beta integrand/RHS, $q = 0$ residue evaluation, joint non-vacuity, balancing sharpness
  counterexample, and `QCalculus.trigonometricBetaIntegral_s2s1`.
- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/ComplexGammaPair.lean`:
  `Complex.complexPairGamma`, reflection identities, unit-modulus theorem on
  $\mathrm{Im}(x) = -1$, and exact evaluations (standard Lean axioms).
- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/DeBrangesWilson.lean`: complex
  de Branges–Wilson kernel/RHS, reflection/conjugation/permutation symmetries, vertical-strip
  integrability, joint non-vacuity, balancing sharpness counterexample, and
  `Complex.deBrangesWilson_integral`.
