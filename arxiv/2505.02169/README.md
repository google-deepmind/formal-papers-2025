# `arXiv:2505.02169v1`: Spectral Parameter Power Series for Zakharov–Shabat Direct and Inverse Scattering Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical discrepancies observed in the compiled source preprint
`ZSdirinv.tex` (`arXiv:2505.02169v1`, *Spectral parameter power
series for Zakharov-Shabat direct and inverse scattering problems*, Vladislav V. Kravchenko),
together with their machine-checked counterexamples and amended theorems under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Note 1: Sign of Exponential Growth Factor for Left Jost Remainders (Theorem 3.3, Eq. (3.32))

- **Source location**: `ZSdirinv.tex:661-689` (Section 3.3, Theorem 3.3 Part (1), Eq. (3.32) at `ZSdirinv.tex:667-671`, and its proof at `ZSdirinv.tex:691-705`).
- **Published statement**: For `\operatorname{Im} \rho > 0`, the paper writes
  $$|\varphi_1(\rho, x) - \varphi_{1,N}(\rho, x)| \le \varepsilon_N(x) \frac{e^{-\operatorname{Im}\rho\, x}}{\sqrt{2 \operatorname{Im}\rho}}$$
  and states that analogous inequalities hold for `\varphi_2, \psi_1, \psi_2`.
- **Note**: The factor `e^{-\operatorname{Im}\rho\, x}` applies to the right Jost
  solutions `\psi_1, \psi_2` (which normalize `e^{i\rho x}`, of modulus `e^{-\operatorname{Im}\rho\, x}`),
  whereas `\varphi_1, \varphi_2` normalize `e^{-i\rho x}`, whose modulus is
  `|e^{-i\rho x}| = e^{+\operatorname{Im}\rho\, x}`. Consequently, for `x > 0` and large
  `\operatorname{Im} \rho > 0`, the published RHS decays exponentially while the true remainder
  grows like `e^{+\operatorname{Im}\rho\, x}`.
- **Counterexample (`Papers/arxiv_2505_02169/JostSPPS.lean`)**:
  `Papers.arxiv_2505_02169.erratum1_counterexample` shows that on the smooth exponentially decaying
  Pöschl–Teller potential `qEx2 2 x = 2 \operatorname{sech} x` (Section 6, Example 2) at `x = 1`,
  `N = 0`, the published bound with `e^{-\operatorname{Im}\rho\, x}` fails along `\rho = k i` for
  sufficiently large `k \in \mathbb{N}`.
- **Amended theorems (`Papers/arxiv_2505_02169/JostSPPS.lean`)**:
  `norm_zsJostPhi_fst_sub_partialSum_le` and `norm_zsJostPhi_snd_sub_partialSum_le` prove the sharp
  bound with `Real.exp (ρ.im * x) / Real.sqrt (2 * ρ.im)` for `\varphi_1, \varphi_2`, while
  `norm_zsJostPsi_fst_sub_partialSum_le` and `norm_zsJostPsi_snd_sub_partialSum_le` preserve
  `Real.exp (-ρ.im * x) / Real.sqrt (2 * ρ.im)` for `\psi_1, \psi_2`.

### 2. Note 2: Missing Nonvanishing Guard in Potential Recovery from `b₀(x)` (Theorem 3.4, Eq. (3.35))

- **Source location**: `ZSdirinv.tex:710-721` (Section 3.3, Theorem 3.4, Eq. (3.35)).
- **Published statement**: Unconditionally asserts for all `x \in \mathbb{R}`:
  $$q(x) = \frac{(e^{x/2}(1 + \operatorname{Re} b_0(x) + \operatorname{Im} b_0(x)))'}{e^{x/2}(\operatorname{Im} b_0(x) - \operatorname{Re} b_0(x) - 1)} + \frac{1}{2} = \frac{\frac{1}{2}(1 + \operatorname{Re} b_0(x) + \operatorname{Im} b_0(x)) + \operatorname{Re} b_0'(x) + \operatorname{Im} b_0'(x)}{\operatorname{Im} b_0(x) - \operatorname{Re} b_0(x) - 1} + \frac{1}{2}.$$
- **Note**: The common denominator `\operatorname{Im} b_0(x) - \operatorname{Re} b_0(x) - 1`
  vanishes at points where `\varphi_1(i/2, x) = \varphi_2(i/2, x)` (where numerator and denominator
  both vanish), so an explicit nonvanishing hypothesis is required for both forms of Eq. (3.35). In
  contrast, `(1 + \operatorname{Re} b_0(x))^2 + (\operatorname{Im} b_0(x))^2 > 0` holds globally
  because `\varphi(i/2, x) \ne 0`.
- **Counterexample (`Papers/arxiv_2505_02169/JostSPPS.lean`)**:
  `Papers.arxiv_2505_02169.erratum2_counterexample` proves that on `qEx2 2` at `x = 0`, where
  `\varphi(i/2, 0) = (-1/4, -1/4)` and `b_0(0) = -5/4 - i/4`, the denominator
  `\operatorname{Im} b_0(0) - \operatorname{Re} b_0(0) - 1 = 0`, and the unguarded quotient with
  totalized division evaluates to `1/2 \ne 2 = qEx2 2 0`.
- **Amended theorems (`Papers/arxiv_2505_02169/JostSPPS.lean`)**:
  `q_eq_of_zsLeftSPPSCoeff_zero_deriv` (first form of Eq. (3.35)) and `q_eq_of_zsLeftSPPSCoeff_zero`
  (second form of Eq. (3.35)) prove the paper's formulas under
  `(zsLeftSPPSCoeff q x 0).im - (zsLeftSPPSCoeff q x 0).re - 1 ≠ 0`;
  `one_add_re_zsLeftSPPSCoeff_zero_sq_add_im_sq_pos` establishes global positivity of the sum of
  squares, and `q_eq_of_zsLeftSPPSCoeff_zero_global` provides an unconditionally valid algebraic
  recovery formula for all `x \in \mathbb{R}`.

### 3. Note 3: Missing Nonvanishing Guard in Potential Recovery from `a₀(x)` (Theorem 3.4, Eq. (3.36))

- **Source location**: `ZSdirinv.tex:710,723-734` (Section 3.3, Theorem 3.4, Eq. (3.36)).
- **Published statement**: Unconditionally asserts for all `x \in \mathbb{R}`:
  $$q(x) = \frac{(e^{-x/2}(1 + \operatorname{Re} a_0(x) - \operatorname{Im} a_0(x)))'}{e^{-x/2}(1 + \operatorname{Re} a_0(x) + \operatorname{Im} a_0(x))} + \frac{1}{2} = \frac{-\frac{1}{2}(1 + \operatorname{Re} a_0(x) - \operatorname{Im} a_0(x)) + \operatorname{Re} a_0'(x) - \operatorname{Im} a_0'(x)}{1 + \operatorname{Re} a_0(x) + \operatorname{Im} a_0(x)} + \frac{1}{2}.$$
- **Note**: Analogously to Note 2, `1 + \operatorname{Re} a_0(x) + \operatorname{Im} a_0(x)`
  vanishes whenever `\psi_1(i/2, x) = \psi_2(i/2, x)`.
- **Counterexample (`Papers/arxiv_2505_02169/JostSPPS.lean`)**:
  `Papers.arxiv_2505_02169.erratum3_counterexample` proves that on `qEx2 2` at `x = 0`, where
  `\psi(i/2, 0) = (-1/4, -1/4)` by evenness, `1 + \operatorname{Re} a_0(0) + \operatorname{Im} a_0(0) = 0`,
  and the unguarded quotients evaluate to `1/2 \ne 2 = qEx2 2 0`.
- **Amended theorems (`Papers/arxiv_2505_02169/JostSPPS.lean`)**:
  `q_eq_of_zsRightSPPSCoeff_zero_deriv` (first form of Eq. (3.36)) and `q_eq_of_zsRightSPPSCoeff_zero`
  (second form of Eq. (3.36)) prove the formulas under
  `1 + (zsRightSPPSCoeff q x 0).re + (zsRightSPPSCoeff q x 0).im ≠ 0`;
  `one_add_re_zsRightSPPSCoeff_zero_sq_add_im_sq_pos` and `q_eq_of_zsRightSPPSCoeff_zero_global`
  give the globally nonvanishing recovery formula for all `x \in \mathbb{R}`.

### 4. Note 4: Sign Misprint in Cayley SPPS Representation of `a(ρ)` (Eq. (4.1))

- **Source location**: `ZSdirinv.tex:774-785` (Section 4, Eq. (4.1)).
- **Published statement**: Writes
  $$\mathbf{a}(\rho) = \left(1 + (z+1)\sum_{n=0}^\infty (-1)^n z^n \operatorname{Re} b_n(0)\right)\left(1 + (z+1)\sum_{n=0}^\infty (-1)^n z^n \operatorname{Re} a_n(0)\right) - (z+1)^2 \left(\sum_{n=0}^\infty (-1)^n z^n \operatorname{Im} b_n(0)\right)\left(\sum_{n=0}^\infty (-1)^n z^n \operatorname{Im} a_n(0)\right).$$
- **Note**: The final product term carries `- (z+1)^2 (...)` instead of `+ (z+1)^2 (...)`.
  Substituting Eqs. (3.28)–(3.31) into `a(\rho) = \varphi_1(\rho, 0)\psi_2(\rho, 0) - \varphi_2(\rho, 0)\psi_1(\rho, 0)`,
  because `\psi_1(\rho, 0)` in Eq. (3.30) carries a leading minus sign, `-\varphi_2(\rho, 0)\psi_1(\rho, 0)`
  contributes `+ (z+1)^2 (...)`.
- **Counterexample (`Papers/arxiv_2505_02169/DirectScattering.lean`)**:
  `Papers.arxiv_2505_02169.erratum4_counterexample` proves that on the one-soliton potential
  `qEx1 1 x = \operatorname{sech} x` (Section 6, Example 1 with `\mu = 1`) at `\rho = i/2`
  (`z = 0`), where `\rho = i/2` is an eigenvalue so `a(i/2) = 0`, the repaired `+` formula
  equals `0`, whereas the published `-` formula evaluates to `1/2 \ne 0`.
- **Amended theorems (`Papers/arxiv_2505_02169/DirectScattering.lean`)**:
  `scatteringA_eq_cayley_tsum` proves the repaired Cayley expansion for `0 < \operatorname{Im} \rho`,
  and `zsScatteringAPartialSum` proves `L¹_loc` and global convergence in measure on `\mathbb{R}`.

### 5. Note 5: Coefficient Misprint in Inverse Equation (5.2)

- **Source location**: `ZSdirinv.tex:885-893` (Section 5, Eq. (5.2)).
- **Published statement**: Writes the middle term of Eq. (5.2) as
  $$-\mathbf{a}(\rho) e^{-i\rho x}(\overline{z}+1)\sum_{n=0}^\infty (-1)^n \overline{z}^n \operatorname{Im} b_n(x).$$
- **Note**: Equation (5.2) arises from `\varphi_1(\rho, x) = \mathbf{b}(\rho)\psi_1(\rho, x) + \mathbf{a}(\rho)\psi_2(-\rho, x)`
  (from Eq. (5.1) written componentwise) upon substituting Eqs. (3.28)–(3.31). Because `\psi_2(-\rho, x)` has SPPS
  coefficients `\operatorname{Re} a_n(x)` (with `z(-\rho) = \overline{z}(\rho)` for
  `\rho \in \mathbb{R}`), the middle term must contain `\operatorname{Re} a_n(x)` rather than
  `\operatorname{Im} b_n(x)`.
- **Counterexample (`Papers/arxiv_2505_02169/InverseScattering.lean`)**:
  `Papers.arxiv_2505_02169.erratum5_counterexample` proves that for `qEx1 1 x = \operatorname{sech} x`
  at `r = 0`, `x = \log 2`, the published LHS using `\operatorname{Im} b_n(x)` evaluates to
  `-(12/5 : ℂ) \ne (-2 : ℂ) = (a(0) - 1)e^{-i\cdot 0\cdot x}` for every truncation order `N`,
  whereas the repaired `zsInvEq1LHS` equals `(a(0) - 1)e^{-i\cdot 0\cdot x}` identically for all `N`.
- **Amended definitions and theorems (`Papers/arxiv_2505_02169/InverseScattering.lean`, `Papers/arxiv_2505_02169/InverseLinearSystem.lean`)**:
  `zsInvEq1LHS` uses `\operatorname{Re} a_n(x)`, satisfies global `L²(\mathbb{R})` convergence
  `tendsto_eLpNorm_zsInvEq1LHS`, and underpins `zsInverseMatrix_mulVec_sub_rhs_cont` and
  `zsInverseMatrix_mulVec_qEx1_one`.

### 6. Formalization Notes on Boundary Cases and Minor Source Typos

- **Nonvanishing guard in Remark 4.2 (Eq. (4.3), `ZSdirinv.tex:833-852`)**:
  The ratio `c(\rho_m) = \varphi_1(\rho_m, 0)/\psi_1(\rho_m, 0)` requires `\psi_1(\rho_m, 0) \ne 0`
  (since `\varphi(\rho_m, 0)` and `\psi(\rho_m, 0)` are nonzero proportional vectors, at least one
  component is nonzero, though the first component can vanish).
  `Papers.arxiv_2505_02169.normingConstant_eq_cayley_tsum` proves Eq. (4.3) under
  `hψ₁ : (zsJostPsi q ρ 0).1 ≠ 0`, and `rem_eigenvalues_zero_psi1_counterexample` constructs the
  shifted potential `q_{\mathrm{shift}}(t) = qEx2 2 (t - \log 2 / 2)` at eigenvalue `\rho = i/2`,
  where `\psi_1(i/2, 0) = 0`, the unguarded ratio gives `0`, and `normingConstant q_shift (I/2) = \sqrt{2} \ne 0`.
- **Typographical slips in `ZSdirinv.tex`**:
  - Section 2 (`ZSdirinv.tex:260-270`) writes `c_{ij}(\rho), i, j \in \{0, 1\}` when referencing the 1-indexed coefficients
    `c_{11}, c_{12}, c_{21}, c_{22}` in the display immediately following it, and states the expansion for `\rho \in \overline{\mathbb{C}^+}` while `\widetilde{\psi}(\rho, x)` requires `\rho \in \mathbb{R}` without compact support / analytic continuation (formalized on `\rho \in \mathbb{R}` in `ScatteringData.lean`).
  - Section 3.2, Eq. (3.23) (`ZSdirinv.tex:530-534`) writes `\frac{1}{2}\int_x^\infty q(t)\,dt` and `\frac{1}{2}\int_{-\infty}^x q(t)\,dt`
    where the Schrödinger potential from Section 3.2 is `Q(t)`.

## Source & Attribution

- **Title**: *Spectral parameter power series for Zakharov-Shabat direct and inverse scattering problems*
- **Author(s)**: Vladislav V. Kravchenko
- **Copyright**: Copyright © 2025 Vladislav V. Kravchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02169 (`arXiv:2505.02169v1`); DOI: https://doi.org/10.1002/mma.11205; Mathematical Methods in the Applied Sciences (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical framework, theorems, remarks, and analytic soliton examples of `arXiv:2505.02169v1` (`ZSdirinv.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or external megatheorems. All paper declarations live inside `namespace Papers.arxiv_2505_02169`.

- **Analytical coverage (Sections 2–6)**: Every mathematical definition, construction, recurrence, convergence theorem, direct/inverse scattering SPPS representation, linear algebraic system `A X = B`, Wronskian diagnostic, and analytic example family (Examples 1–4) in `ZSdirinv.tex` is proved unconditionally under standard Lean axioms, building on shared Schrödinger Jost and Fourier–Laguerre Hardy-space infrastructure in `TauCeti` and `PaperLib`.
- **Formalization notes repaired**: Five mathematical discrepancies in `ZSdirinv.tex` (sign of the exponential growth factor in Eq. (3.32) for `\varphi_1, \varphi_2`, missing nonvanishing denominators in Eqs. (3.35)–(3.36), sign misprint in Eq. (4.1) for `a(\rho)`, and coefficient misprint `\operatorname{Im} b_n` vs `\operatorname{Re} a_n` in Eq. (5.2)), together with the `\psi_1(\rho_m, 0) \ne 0` boundary guard in Remark 4.2, Eq. (4.3), are repaired and accompanied by machine-checked counterexamples in `## Formalization Notes`.
- **Computational illustrations excluded**: Section 6 also reports Matlab R2024a numerical experiments (condition numbers, discrete grid choices, root-finding residuals, and six `.eps` error plots `Fig1`–`Fig6`); these floating-point numerical runs are engineering/computational illustrations rather than mathematical theorems, while the underlying analytic potential properties, exact scattering formulas, and closed-form eigenvalues for Examples 1–4 are formalized in full.

## Module Overview

- `Papers/arxiv_2505_02169/Defs.lean`: Section 2 Zakharov–Shabat system `IsZSSolution`, Wronskian `zsWronskian`, spectral-reflection involution `zsTilde`, and piecewise-`C¹` decaying potential predicate `IsPiecewiseC1Real` with `L¹(ℝ)` and vanishing-at-infinity consequences from `L_{1,1}(ℝ)` moments of `q²` and `q'`.
- `Papers/arxiv_2505_02169/JostSolutions.lean`: Volterra Neumann construction (`zsVolterraIter`, `zsJostPhi`, `zsJostPsi`), asymptotic normalizations, IVP uniqueness, conjugation symmetries, nonvanishing, and `q = 0` values.
- `Papers/arxiv_2505_02169/ScatteringData.lean`: Jost Wronskian normalizations, `scatteringA`, `scatteringB`, unitarity `|a(r)|² + |b(r)|² = 1`, `reflectionCoeff`, `transmissionCoeff`, `IsZSEigenvalue`, `normingConstant`, `ScatteringData`, and `q = 0` scattering data.
- `Papers/arxiv_2505_02169/SchrodingerSPPS.lean`: Section 3.1–3.2 Darboux reductions `zsPot1`, `zsPot2`, `zsU`, `zsV`, Carathéodory equivalence with `ODE.jostLeft` / `ODE.jostRight`, Fourier–Laguerre coefficients `schrRightSPPSCoeff` / `schrLeftSPPSCoeff`, Hardy-space `H²(𝔻)` memberships, endpoint sums, and nonvanishing at `\rho = i/2`.
- `Papers/arxiv_2505_02169/AbelSecondSolution.lean`: Section 3.2 Abel second-solution asymptotics (`abelSecondRight`), `L¹` derivative integrability, and half-line Wronskian integral identity `wronskian_factor_eq_integral`.
- `Papers/arxiv_2505_02169/AbelRecurrence.lean`: Abel recurrent integration sequences `sppsRightJ1`, `sppsRightJ2`, `sppsLeftI1`, `sppsLeftI2` and exact recurrence theorems `schrRightSPPSCoeff_eq_abel_recurrence`, `schrLeftSPPSCoeff_eq_abel_recurrence`, `zsRightSPPSCoeff_eq_abel_recurrence`, and `zsLeftSPPSCoeff_eq_abel_recurrence`.
- `Papers/arxiv_2505_02169/SolitonSymmetries.lean`: First-moment exponential-decay helpers, complex Euler transformation `complex_ordinaryHypergeometric_euler_transform`, and translation/negation symmetries for Zakharov–Shabat Jost solutions and scattering coefficients.
- `Papers/arxiv_2505_02169/SolitonExamples.lean`: Section 6 Examples 1 (`qEx1 μ`), 3 (`qEx3`), and 4 (`qEx4`) — regularity, moments, exact scattering data, and eigenvalue characterizations (`\mu = 1, \pi` and `-2\sqrt{2}`-scaled solitons).
- `Papers/arxiv_2505_02169/SolitonPoeschlTeller.lean`: Section 6 Example 2 Pöschl–Teller family (`qEx2 μ`): hypergeometric Jost solutions, Gamma-ratio `scatteringA_qEx2`, reflection-formula `scatteringB_qEx2`, discrete eigenvalue classification `isZSEigenvalue_qEx2_iff` (`5` eigenvalues for `\mu = 5 + \pi/7`), and rational `μ = 2` evaluations.
- `Papers/arxiv_2505_02169/JostSPPS.lean`: Section 3.3 ZS Jost SPPS coefficients (`zsLeftSPPSCoeff`, `zsRightSPPSCoeff`), Hardy-space extensions, upper-half-plane and `L²(ℝ)` remainder estimates (Note 1 repaired), recovery formulas from `b₀` and `a₀` (Formalization notes 2 & 3 repaired + globally nonvanishing formulas), and `erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample`.
- `Papers/arxiv_2505_02169/DirectScattering.lean`: Section 4 Cayley SPPS expansions `scatteringA_eq_cayley_tsum` (Note 4 repaired), `zsScatteringAPartialSum` / `zsScatteringBPartialSum`, `L¹_loc` and measure convergence on `ℝ`, truncation criteria `truncationErrLeft` / `truncationErrRight`, guarded `normingConstant_eq_cayley_tsum`, and `erratum4_counterexample` / `rem_eigenvalues_zero_psi1_counterexample`.
- `Papers/arxiv_2505_02169/InverseScattering.lean`: Section 5 inverse equations (5.2)–(5.5) (`zsInvEq1LHS`, `zsInvEq2LHS`, `zsInvEq3LHS`, `zsInvEq4LHS`, with Note 5 repaired), `L²(ℝ)` and pointwise convergence, exact `qEx1 1` SPPS coefficients, and `erratum5_counterexample`.
- `Papers/arxiv_2505_02169/InverseLinearSystem.lean`: Section 5 linear system Eqs. (5.6)–(5.7) (`zsInverseMatrix`, `zsInverseCoeffVec`, `zsInverseRHS`), continuous/discrete row residuals, discrete-row convergence, exact `A X = B` satisfaction on `qEx1 1`, and the Section 5 Wronskian diagnostic at `\rho = i/2`.

## Shared Upstream Foundations Used

- `TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On`, `TauCeti.Analysis.ODE.Gronwall`, `TauCeti.Analysis.SpecialFunctions.{Hyperbolic,OrdinaryHypergeometric}`, `TauCeti.Analysis.Fourier.Hardy.*`
- `PaperLib.Analysis.OrthogonalPolynomials.Laguerre.EndpointConvergence`
- `PaperLib.Analysis.ODE.SchrodingerJost.{FaddeevPotential,CaratheodorySol,LevinKernel,JostSolution,JostUniqueness}`
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.{Gauss,Balanced,ComplexSummation,Kummer}`
