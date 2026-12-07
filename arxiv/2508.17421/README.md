# Formalization of `arXiv:2508.17421v2` — *Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle and reciprocal transformation applications*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle and reciprocal transformation applications*
- **Author(s)**: Colin Rogers, Adriana C. Briozzo
- **Copyright**: Copyright © 2025 Colin Rogers, Adriana C. Briozzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17421 (`arXiv:2508.17421v2`); DOI: https://doi.org/10.46298/ocnmp.16483; Open Communications in Nonlinear Mathematical Physics, Volume 5 (October 13, 2025) ocnmp:16483
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Root umbrella**: `Papers/arxiv_2508_17421.lean` (`Papers.arxiv_2508_17421`)
- **Mathematical scope**: Formalizes all mathematical definitions, reductions, transformations, and exact solutions in `OCNMP__3_.tex` (`arXiv:2508.17421v2`) across Section 2 (Ermakov symmetry reduction, Pinney's nonlinear superposition principle, and Airy representation), Section 3 (Stefan-type moving boundary problems, exponent uniqueness, Airy–Ermakov exact solvability, and involutory temporal modulation transformations $T^*$), and the Appendix (conservation-law reciprocal transformation $R^*$ and reciprocally associated moving boundary problems `(A1)`–`(A9)`). Two minor exponent typographical slips in the source text are documented collegially below in `## Formalization Notes` alongside formal counterexamples and repaired theorems.
- **Reused mathematical libraries**:
  - `TauCeti.Analysis.SpecialFunctions.Airy.Basic` (`TauCeti.airyAi`, `TauCeti.airyBi`)
  - `PaperLib.Analysis.SpecialFunctions.Airy` (`Real.airyAi`, `Real.airyBi`, Airy differential equations, Wronskian $\pi^{-1}$, linear independence)
  - `PaperLib.Analysis.ODE.Wronskian` (`TauCeti.scalarWronskian`, Abel constancy)
  - `PaperLib.Analysis.ODE.Ermakov` (`ODE.IsHillLinearSol`, `ODE.IsErmakovSol`, `ODE.ermakovInvariant`, `ODE.ermakovSuperposition`, `ODE.airyErmakovAi`, `ODE.airyErmakovBi`)

---

## Mathematical Overview

1. **Reusable Classical Ermakov–Pinney & Airy Amplitude Theory (`PaperLib/Analysis/ODE/Ermakov.lean`)**:
   - Formalizes linear auxiliary equations $\Omega''(z) + q(z)\Omega(z) = 0$, classical Ermakov–Pinney equations $\Psi''(z) + q(z)\Psi(z) = k\Psi(z)^{-3}$, constancy of the Ermakov–Lewis invariant $I_k(\Omega, \Psi) = (\Omega\Psi' - \Omega'\Psi)^2 + k(\Omega/\Psi)^2$, Pinney's nonlinear superposition $\Psi = \sqrt{c_1\Omega_1^2 + 2c_2\Omega_1\Omega_2 + c_3\Omega_2^2}$ with $(c_1 c_3 - c_2^2) W^2 = k$, Cauchy initial-value completeness, global positive-definite boundary-value realization, involutory gauge-time autonomisation, and the scaled Airy fundamental system for $q(z) = z/2$.
2. **Third-Order Evolution PDE, Ermakov Symmetry Reduction & Airy Superposition (`EvolutionPDE.lean`, `SymmetryReduction.lean`, `AirySuperposition.lean`)**:
   - Models classical solutions of $u_t + u_{xxx} + \lambda (t + a)^\mu u^{-4} u_x = 0$ (`Papers.arxiv_2508_17421.IsModulatedThirdOrderPDESolOn`), proves the general similarity insertion identity (`Papers.arxiv_2508_17421.modulatedThirdOrderPDE_similarityAnsatz_eq`) for $u(x, t) = (t + a)^m \Psi(x / (t + a)^n)$, characterizes the scaling exponents $(m, n, \mu) = (-1/3, 1/3, -2)$ (`Papers.arxiv_2508_17421.symmetryExponents_iff`), establishes bidirectional equivalence between the reduced third-order ODE $\Psi''' - \frac{1}{3}(\xi\Psi)' + \lambda\Psi^{-4}\Psi' = 0$ (`Papers.arxiv_2508_17421.IsReducedThirdOrderODESolOn`) and its first integral $\Psi'' - \frac{1}{3}\xi\Psi - \frac{\lambda}{3}\Psi^{-3} = \zeta$ (`Papers.arxiv_2508_17421.IsZetaReducedSolOn`), proves the Wronskian–linear-independence equivalence for $\Omega_{zz} + (z/2)\Omega = 0$ (`Papers.arxiv_2508_17421.wronskian_ne_zero_iff_linearIndependent_of_isHillLinearSol`) and Pinney's nonlinear superposition (`Papers.arxiv_2508_17421.isZetaReducedSol_zero_ermakovSuperposition_of_linearIndependent`, `Papers.arxiv_2508_17421.isZetaReducedSolOn_zero_ermakovSuperposition`), and constructs Airy solutions via $-2^{-1/3}\xi/\epsilon = 3^{-1/3}\xi$ (`Papers.arxiv_2508_17421.airySymmetryProfile`, `Papers.arxiv_2508_17421.isZetaReducedSolOn_zero_airySymmetryProfile`).
3. **Stefan-Type Moving Boundary Problems (`MovingBoundary.lean`, `MovingBoundarySolvability.lean`)**:
   - Formalizes the moving boundary system (`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`) on $0 < x < S(t)$, $t > 0$ with $S(t) = \gamma(t + a)^{1/3}$ and $S(0) = \gamma a^{1/3}$, proves the exact boundary reductions and uniqueness of exponents $i = j = k = -1$ (`Papers.arxiv_2508_17421.similarity_exponents_of_isStefanMovingBoundarySol`), establishes bidirectional equivalence with `Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`, derives the $\zeta$-integrated parameter compatibility $\frac{1}{3}L_m = \frac{1}{3}P_m + \zeta$ and $H_0 = \zeta$ ($L_m = P_m$ and $H_0 = 0$ at $\zeta = 0$), and proves constructive Airy–Ermakov solvability both for arbitrary $\lambda, a, \gamma, P_m > 0$ (`Papers.arxiv_2508_17421.exists_airySymmetryProfile_isStefanMovingBoundarySol`) and at $\lambda = 0$ (`Papers.arxiv_2508_17421.exists_airySymmetryProfile_isStefanMovingBoundarySol_of_lam_zero`).
4. **Involutory Temporal Modulation Transformation $T^*$ (`TemporalModulation.lean`, `TemporalModulationPDE.lean`, `TemporalModulationStefan.lean`)**:
   - Formalizes $dt^* = \rho(t)^{-2}\,dt$, $x^* = x$, $u^* = \rho(t)^{-1} u$, $\rho^* = \rho^{-1}$, proves $T^{**} = I$ both for mutually inverse diffeomorphism pairs (`Papers.arxiv_2508_17421.IsTemporalModulationMapOn.dual`, `Papers.arxiv_2508_17421.temporalModulationField_involutive_on`) and directly for the integral coordinate $t^*(t) = t^*_0 + \int_{t_0}^t \rho(s)^{-2}\,ds$ (`Papers.arxiv_2508_17421.modulatedTimeCoord_dual_involutive`), establishes two-way covariance for the temporally modulated third-order PDE class (`Papers.arxiv_2508_17421.isTemporallyModulatedPDESolOn_temporalModulationField_iff`) and Stefan moving boundary problems (`Papers.arxiv_2508_17421.isTemporallyModulatedStefanSol_temporalModulationField_iff`), and instantiates the theory on the non-constant modulation $\rho(t) = (1 + t^2)^{-1/2}$ ($t^*(t) = t + t^3/3$).
5. **Reciprocal Transformation $R^*$ & Reciprocal Moving Boundary Problem (`ReciprocalTransformation.lean`, `ReciprocalStefan.lean`, `ReciprocalBoundary.lean`)**:
   - Proves conservation-law closure of $dx^* = u\,dx + [-u_{xx} + \frac{\lambda}{3}u^{-3}(t + a)^{-2}]\,dt$ (`(A1)`–`(A2)`), derives the inverse differential `(A3)` and reciprocal evolution equation `(A4)` under $u^* = 1/u$, proves the repaired $(u^*)^3$ reciprocal Stefan moving boundary transfer theorem (`(A5)`, `Papers.arxiv_2508_17421.isReciprocalStefanMovingBoundarySol_of_isStefanMovingBoundarySol`), constructs the explicit antiderivative coordinate $X^*(x, t) = c_0 - \zeta\ln(t + a) + \int_0^{x/(t+a)^{1/3}} \Psi(\eta)\,d\eta$ and its smooth inverse (`Papers.arxiv_2508_17421.isReciprocalCoordinatePairOn_similarityReciprocalCoord`), establishes constancy of $x^*|_{x=0}$ and $H_0 = 0$ at $\zeta = 0$ (`(A6)`) together with the logarithmic reciprocal boundary formulas `(A7)`–`(A9)` (`Papers.arxiv_2508_17421.deriv_movingBoundary_reciprocalCoord_eq_boundaryCondI`, `Papers.arxiv_2508_17421.reciprocalMovingBoundary_eq_neg_zeta_mul_log`), and exhibits joint Airy–Ermakov solutions solving both the original and reciprocal Stefan problems simultaneously (`Papers.arxiv_2508_17421.exists_airy_reciprocalStefanMovingBoundarySol`).

---

## Source-to-Lean Correspondence

| Paper Item (`OCNMP__3_.tex`, `arXiv:2508.17421v2`) | Module | Key Declarations (`Papers.arxiv_2508_17421.*`) |
| :--- | :--- | :--- |
| Sec. 2, Eq. `\label{ec}` (`line 197`) | `EvolutionPDE.lean` | `IsModulatedThirdOrderPDESolOn`, `isModulatedThirdOrderPDESolOn_neg_two_iff` |
| Sec. 2, Eq. `\label{trans}` & insertion (`lines 201–205`) | `EvolutionPDE.lean`, `SymmetryReduction.lean` | `similarityVar`, `similarityAnsatz`, `modulatedThirdOrderPDE_similarityAnsatz_eq`, `isModulatedThirdOrderPDESolOn_similarityAnsatz_iff` |
| Sec. 2, Exponents & Eq. `\label{ecc}` (`lines 206–209`) | `SymmetryReduction.lean` | `symmetryExponents_iff`, `ermakovSimilarityAnsatz`, `IsReducedThirdOrderODESolOn`, `isModulatedThirdOrderPDESolOn_ermakovSimilarityAnsatz_iff` |
| Sec. 2, Eq. `\label{zeta}` (`line 212`) | `SymmetryReduction.lean` | `IsZetaReducedSolOn`, `IsZetaReducedSolOn.isReducedThirdOrderODESolOn`, `exists_zeta_isZetaReducedSolOn_of_convex` |
| Sec. 2, Eq. `\label{reduction}` & Pinney superposition (`lines 213–226`) | `AirySuperposition.lean`, `PaperLib/Analysis/ODE/Ermakov.lean` | `ermakovScalingEps`, `ermakovCouplingConst`, `isZetaReducedSol_zero_iff_isErmakovSol`, `wronskian_ne_zero_iff_linearIndependent_of_isHillLinearSol`, `isZetaReducedSol_zero_ermakovSuperposition_of_linearIndependent`, `isZetaReducedSolOn_zero_ermakovSuperposition`, `ODE.isErmakovSol_ermakovSuperposition_of_wronskian` |
| Sec. 2, Airy formula Eq. (10) (`line 230`) | `AirySuperposition.lean` | `airySymmetryProfile`, `isZetaReducedSol_zero_airySymmetryProfile`, `isZetaReducedSolOn_zero_airySymmetryProfile`, `isModulatedThirdOrderPDESolOn_airySymmetryProfile`, `not_isZetaReducedSolOn_zero_printedAirySymmetryProfile_one_zero_one` |
| Sec. 3, Eqs. `\label{ec1}`–`\label{cero}` & $S(t) = \gamma(t+a)^{1/3}$ (`lines 237–252`) | `MovingBoundary.lean` | `IsStefanMovingBoundarySol`, `similarityMovingBoundary`, `deriv_similarityMovingBoundary` |
| Sec. 3, Boundary Conditions (I)–(III) (`lines 256–290`) | `MovingBoundary.lean`, `MovingBoundarySolvability.lean` | `boundaryCondI_ermakovSimilarityAnsatz_iff`, `eq_neg_one_of_boundaryCondI`, `boundaryCondII_ermakovSimilarityAnsatz_iff`, `eq_neg_one_of_boundaryCondII`, `boundaryCondIII_ermakovSimilarityAnsatz_iff`, `eq_neg_one_of_boundaryCondIII`, `isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff`, `exists_airySymmetryProfile_isStefanMovingBoundarySol`, `exists_airySymmetryProfile_isStefanMovingBoundarySol_of_lam_zero` |
| Sec. 3, Involutory transformation $T^*$ (`lines 292–296`) | `TemporalModulation.lean`, `TemporalModulationPDE.lean`, `TemporalModulationStefan.lean` | `modulatedTimeCoord_dual_involutive`, `IsTemporalModulationMapOn.dual`, `temporalModulationField_involutive_on`, `isTemporallyModulatedPDESolOn_temporalModulationField_iff`, `isTemporallyModulatedStefanSol_temporalModulationField_iff`, `exists_temporallyModulatedStefanSol_cubic_airy_witness` |
| Appendix, Eqs. `\label{a1}`–`\label{a2}` (`lines 317–323`) | `ReciprocalTransformation.lean` | `reciprocalFlux`, `partialT_eq_partialX_reciprocalFlux_iff`, `IsReciprocalCoordinatePairOn` |
| Appendix, Eqs. `(A3)` & `(A4)` (`lines 325–330`) | `ReciprocalTransformation.lean` | `partialX_Xinv_eq`, `partialT_Xinv_eq`, `IsReciprocalEvolutionPDESolOn`, `isReciprocalEvolutionPDESolOn_iff_modulatedThirdOrderPDE` |
| Appendix, Eq. `(A5)` & reciprocal Stefan problem (`lines 335–344`) | `ReciprocalStefan.lean`, `ReciprocalBoundary.lean` | `reciprocalBoundaryFlux_eq`, `IsReciprocalStefanMovingBoundarySol`, `isReciprocalStefanMovingBoundarySol_of_isStefanMovingBoundarySol`, `not_printedReciprocalBoundaryA5_of_airyStefanSol`, `not_printedReciprocalBoundaryZero_of_airyStefanSol` |
| Appendix, Eqs. `(A6)`–`(A9)` (`lines 347–366`) | `ReciprocalBoundary.lean` | `deriv_zero_reciprocalCoord_of_isZetaReducedSol_zero`, `deriv_movingBoundary_reciprocalCoord_eq_boundaryCondI`, `deriv_movingBoundary_reciprocalCoord`, `movingBoundary_reciprocalCoord_eq_log_add_const`, `reciprocalMovingBoundary_zero`, `reciprocalMovingBoundary_eq_neg_zeta_mul_log`, `similarityReciprocalCoord_neg_profilePrimitive_movingBoundary_eq`, `exists_airy_reciprocalStefanMovingBoundarySol` |

---

## Formalization Notes

Two minor local algebraic exponent typographical slips in `OCNMP__3_.tex` (`arXiv:2508.17421v2`, published as Colin Rogers and Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle and reciprocal transformation applications*, *Open Communications in Nonlinear Mathematical Physics*, Vol. 5, 2025, ocnmp:16483; note that `v2` restored the missing differential `dt` in `(A7)` at `line 354`, while retaining the two exponent slips below as well as minor notation typos `s(0)=S_0` at `line 250` and `(t+a)^{-}` at `line 357`) are resolved with formal counterexamples and repaired statements; once corrected, all derivations and main results of the paper hold as stated:

1. **Airy Argument Exponent in Section 2 (`OCNMP__3_.tex:230`, `arXiv:2508.17421v2`)**:
   - **Printed formula**:
     $$\Psi = \sqrt{c_1 A_i^2(-2^{1/3}\xi/\epsilon) + 2c_2 A_i(-2^{1/3}\xi/\epsilon) B_i(-2^{1/3}\xi/\epsilon) + c_3 B_i^2(-2^{1/3}\xi/\epsilon)}.$$
   - **Mathematical note**: Under $\xi = \epsilon z$ (`line 213`, with $\epsilon^3 = -3/2$), the auxiliary linear equation (`line 222`) is $\Omega_{zz} + \frac{z}{2}\Omega = 0$. Since classical Airy functions satisfy $Y''(y) = y Y(y)$, setting $\Omega(z) = Y(\alpha z)$ gives $\Omega_{zz}(z) = \alpha^3 z \Omega(z)$, which matches $\Omega_{zz} + (z/2)\Omega = 0$ at $\alpha = -2^{-1/3}$ rather than $-2^{1/3}$ (giving argument $-2^{-1/3}\xi/\epsilon = 3^{-1/3}\xi$), whereas $\alpha = -2^{1/3}$ solves $\Omega_{zz} + 2 z \Omega = 0$ and $\tilde{\Psi}_{zz} + 2 z \tilde{\Psi} = (2^{2/3}/\pi^2)\tilde{\Psi}^{-3}$.
   - **Lean counterexamples & repair (`Papers/arxiv_2508_17421/AirySuperposition.lean`)**:
     - `Papers.arxiv_2508_17421.printedAirySymmetryProfile`, `Papers.arxiv_2508_17421.contDiff_printedAirySymmetryProfile_one_zero_one`, `Papers.arxiv_2508_17421.printedAirySymmetryProfile_one_zero_one_pos`, `Papers.arxiv_2508_17421.isErmakovSol_printedAirySymmetryProfile_one_zero_one`, `Papers.arxiv_2508_17421.not_isErmakovSolOn_printedAirySymmetryProfile_one_zero_one`, and `Papers.arxiv_2508_17421.not_isZetaReducedSolOn_zero_printedAirySymmetryProfile_one_zero_one` exhibit the $(c_1, c_2, c_3) = (1, 0, 1)$ profile (smooth and strictly positive on $\mathbb{R}$) and refute the positive-exponent Airy formula on every nonempty open interval $(z_1, z_2)$ for every $k^* \in \mathbb{R}$ and on every $(0, \gamma)$ ($\gamma > 0$) for every $\lambda \in \mathbb{R}$.
     - `Papers.arxiv_2508_17421.airySymmetryProfile`, `Papers.arxiv_2508_17421.neg_two_rpow_neg_third_div_ermakovScalingEps`, `Papers.arxiv_2508_17421.isZetaReducedSol_zero_airySymmetryProfile`, `Papers.arxiv_2508_17421.isZetaReducedSolOn_zero_airySymmetryProfile`, `Papers.arxiv_2508_17421.isReducedThirdOrderODESol_airySymmetryProfile`, and `Papers.arxiv_2508_17421.isModulatedThirdOrderPDESolOn_airySymmetryProfile` formalize the repaired $-2^{-1/3}\xi/\epsilon$ representation.

2. **Reciprocal Boundary Flux Exponent on $u^*$ in the Appendix (`OCNMP__3_.tex:340`, `343`, `arXiv:2508.17421v2`)**:
   - **Printed formulas**: Equation `(A5)` (`line 340`) and the fixed-boundary flux equation (`line 343`) write
     $$\frac{\partial}{\partial x^*}\left(\frac{1}{u^*}\frac{\partial}{\partial x^*}\left(\frac{1}{u^*}\right)\right)\frac{1}{u^*} - \frac{\lambda}{3} u^{*4}(t^* + a)^{-2} = L_m S^i \dot{S} \quad \text{and} \quad H_0 (t^* + a)^k.$$
   - **Mathematical note**: In `(A3)` (`line 326`), multiplying the conservation-law $dt$-flux $-u_{xx} + (\lambda/3) u^{-3}(t + a)^{-2}$ by $-u^*$ gives $\partial_{x^*}((u^*)^{-1}\partial_{x^*}(u^*)^{-1}) - (\lambda/3) u^{*4}(t^* + a)^{-2}$, which is exact in `(A3)` and `(A4)`. Dividing by $u^* = 1/u$ to recover $u_{xx} - (\lambda/3)(t + a)^{-2} u^{-3}$ yields the cubic term $-(\lambda/3) u^{*3}(t^* + a)^{-2}$ since $u^{-3} = (u^*)^3$.
   - **Lean counterexamples & repair (`Papers/arxiv_2508_17421/ReciprocalStefan.lean`, `Papers/arxiv_2508_17421/ReciprocalBoundary.lean`)**:
     - `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux`, `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux_sub_reciprocalBoundaryFlux`, `Papers.arxiv_2508_17421.not_printedReciprocalBoundaryA5_of_airyStefanSol`, and `Papers.arxiv_2508_17421.not_printedReciprocalBoundaryZero_of_airyStefanSol` exhibit a smooth strictly positive Airy–Ermakov solution ($\lambda = 3$, $a = 1$, $\gamma = 1$, $P_m = L_m = 1$, $H_0 = 0$, $i = j = k = -1$, $S_0 = 1$) where the quartic $u^{*4}$ expressions fail on both $x = S(t)$ (e.g., at $t^* = 7$, where $u^* = 2 \neq 1$) and $x = 0$ (for $t^* > 0$).
     - `Papers.arxiv_2508_17421.reciprocalBoundaryFlux`, `Papers.arxiv_2508_17421.reciprocalBoundaryFlux_eq`, `Papers.arxiv_2508_17421.IsReciprocalStefanMovingBoundarySol`, `Papers.arxiv_2508_17421.isReciprocalStefanMovingBoundarySol_of_isStefanMovingBoundarySol`, and `Papers.arxiv_2508_17421.exists_airy_reciprocalStefanMovingBoundarySol` formalize the repaired cubic $(u^*)^3$ system.

---

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Analysis/ODE/Ermakov.lean` | 1,319 |
| `Papers/arxiv_2508_17421/EvolutionPDE.lean` | 518 |
| `Papers/arxiv_2508_17421/SymmetryReduction.lean` | 600 |
| `Papers/arxiv_2508_17421/AirySuperposition.lean` | 724 |
| `Papers/arxiv_2508_17421/MovingBoundary.lean` | 609 |
| `Papers/arxiv_2508_17421/MovingBoundarySolvability.lean` | 478 |
| `Papers/arxiv_2508_17421/TemporalModulation.lean` | 627 |
| `Papers/arxiv_2508_17421/TemporalModulationPDE.lean` | 449 |
| `Papers/arxiv_2508_17421/TemporalModulationStefan.lean` | 696 |
| `Papers/arxiv_2508_17421/ReciprocalTransformation.lean` | 587 |
| `Papers/arxiv_2508_17421/ReciprocalStefan.lean` | 616 |
| `Papers/arxiv_2508_17421/ReciprocalBoundary.lean` | 530 |
| `Papers/arxiv_2508_17421.lean` | 167 |
| **Total (`Papers/arxiv-2508.17421*`)** | **6,601** |
