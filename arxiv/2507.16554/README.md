# Formalization of `arXiv:2507.16554v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, and Nikolaos
Pallikarakis, *"Neumann series of Bessel functions in direct and inverse spherically symmetric
transmission eigenvalue problems"* (`arXiv:2507.16554v1`).

All definitions, identities, propositions, theorems, analytical examples, and formalization notes
counterexamples in this directory compile inside `namespace Papers.arxiv_2507_16554` with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Sign, prefactor, recursive-sign, and unsigned-series discrepancies in `arXiv:2507.16554v1`
(affecting `eq:CharEq2`, `CharEq` / `eq:NewCharEq`, Remark `recursive`, and `Eqsn` together with
its indicator applications `RemarkEpsilon` / `IndDirect` and `RemarkEpsilonAtDelta`), plus a
four-decimal parameter rounding in Example 2, are detailed with amended theorems and compiling
counterexamples in [Formalization Notes](#formalization-notes).

This document records mathematical statement discrepancies and numerical rounding observations in
the compiled preprint source
`TransmissionEigenvalueProblemWithNsbf_arxiv.tex` (`arXiv:2507.16554v1`),
alongside the amended theorems and compiling Lean 4 counterexamples in this formalization.

### 1. Missing Overall Minus Sign in Equation `(eq:CharEq2)`

* **Source location**: Section 3, `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`, line 281.
* **Source statement**:
  $$D_0(k) = \left(\frac{\cos k}{n^{1/4}(1)} + \frac{n'(1)\sin k}{4 n^{5/4}(1)\,k}\right) z(k, 0) + n^{1/4}(1)\frac{\sin k}{k}\dot{z}(k, 0).$$
* **Note**: Differentiating $y(r) = z(\zeta(r)) n(r)^{-1/4}$ with $\zeta(r) = \int_r^1 \sqrt{n(t)}\,dt$
  and $\zeta'(r) = -\sqrt{n(r)}$ at $r = 1$ ($\zeta(1) = 0$) gives
  $$y'(1) = -\dot{z}(k, 0)\, n^{1/4}(1) - \frac{n'(1)}{4 n^{5/4}(1)}\, z(k, 0), \qquad y(1) = z(k, 0)\, n^{-1/4}(1).$$
  Substituting into $D_0(k) = \frac{\sin k}{k} y'(1) - \cos(k) y(1)$ yields an overall minus sign
  in front of the right-hand side of `eq:CharEq2`.
* **Amended declaration**: `Papers.arxiv_2507_16554.charFuncD0_eq_endpoint`
  (`LiouvilleTransform.lean`).
* **Counterexample**: `Papers.arxiv_2507_16554.eqCharEq2_rhs_counterexample_const_four`
  (`ErrataCounterexamples.lean`) proves that for the admissible uniform refractive index
  $n(r) \equiv 4$ at $k = \pi / 2$, the unnegated right-hand side of `eq:CharEq2` evaluates to
  $2 / \pi$, whereas $D_0(\pi / 2) = -2 / \pi$.

### 2. Omitted $n(0)^{-1/4}$ Prefactor in Proposition `CharEq` / `(eq:NewCharEq)`

* **Source location**: Section 3, `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`, lines 287–310.
* **Source statement**: $D_0(k) = a(k)\,\phi(k, \delta) + b(k)\,S(k, \delta)$ with
  $a(k) = n^{1/4}(1)\frac{\sin k}{k}$ and
  $b(k) = -\left(\frac{\cos k}{n^{1/4}(1)} + \frac{n'(1)\sin k}{4 n^{5/4}(1)\,k}\right)$.
* **Note**: Because `eq:ConditionsEquivalence` (line 306) satisfies
  $z(k, 0) = n^{-1/4}(0)\,S(k, \delta)$ and $\dot{z}(k, 0) = -n^{-1/4}(0)\,\phi(k, \delta)$,
  substituting into the corrected `eq:CharEq2` preserves the factor $n(0)^{-1/4} > 0$:
  $$D_0(k) = n(0)^{-1/4}\bigl(a(k)\,\phi(k, \delta) + b(k)\,S(k, \delta)\bigr).$$
  Note that the double sign discrepancy (omitted overall minus sign in `eq:CharEq2` together with
  omitted $n(0)^{-1/4}$) leaves the signs of $a(k)$ and $b(k)$ consistent with the corrected
  formula, and because $n(0)^{-1/4} \neq 0$, the zero sets and multiplicities of $D_0(k)$ and
  $a(k)\,\phi(k, \delta) + b(k)\,S(k, \delta)$ coincide (`charFuncD0_eq_zero_iff`).
* **Amended declarations**: `Papers.arxiv_2507_16554.charFuncD0_eq_fundamental` and
  `Papers.arxiv_2507_16554.charFuncD0_eq_zero_iff` (`LiouvilleTransform.lean`), and
  `Papers.arxiv_2507_16554.tepApproxD0` vs `tepApproxScaledD0`
  (`CharacteristicConvergence.lean`).
* **Counterexample**: `Papers.arxiv_2507_16554.eqNewCharEq_rhs_counterexample_const_four`
  (`ErrataCounterexamples.lean`) proves that at $n(r) \equiv 4$ and $k = \pi / 2$, omitting
  $n(0)^{-1/4} = 1/\sqrt{2}$ yields $-2\sqrt{2}/\pi \neq -2/\pi = D_0(\pi / 2)$.

### 3. Sign Convention Discrepancy in Remark `recursive` Beyond $n = 0$

* **Source location**: Section 2, `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`, lines 180–189.
* **Source statement**: Recursive formulas for $\sigma_n(x)$ with $\sigma_{2n}(x) = x^{2n} g_n(x) / 2$
  and $\sigma_{2n+1}(x) = x^{2n+1} s_n(x) / 2$, using
  $\sigma_n(x) = \frac{2n+1}{2n-3}(x^2 \sigma_{n-2}(x) + c_n f(x) \theta_n(x))$.
* **Note**: In the NSBF series representations of `eq:STrn` and `eq:PhiTrun` (Theorem
  `Th NSBF old`, lines 147–164), the Fourier–Legendre expansions of the Poulsen–Marchenko
  transmutation kernel $K(x, t)$ pair $j_{2m}(\rho x)$ and $j_{2m+1}(\rho x)$ with the
  alternating-sign moments $g_m(x) = (-1)^m \beta_{2m}(x)$ and $s_m(x) = (-1)^m \beta_{2m+1}(x)$,
  where $\beta_k(x) = (2k+1) x \int_{-1}^1 K(x, x s) P_k(s)\,ds$. While the base cases $m = 0$
  ($(-1)^0 = 1$) agree unconditionally (`nsbfRecCoeffG_zero` and `nsbfRecCoeffS_zero` in
  `SturmLiouvilleBasis.lean`), the unnegated recurrence in Remark `recursive` tracks the
  non-alternating Legendre moments $\beta_k(x)$ rather than $(-1)^{\lfloor k/2 \rfloor}\beta_k(x)$
  and therefore disagrees in sign with $g_m(x)$ at $m = 1$ (since $(-1)^1 = -1$).
* **Counterexample**: `Papers.arxiv_2507_16554.nsbfRecCoeffG_ne_slNsbfCosCoeff_const_one`
  (`ErrataCounterexamples.lean`) proves that for $L = 1$, constant potential $q(x) \equiv 1$,
  $f(x) = \phi(0, x) = \cosh x$, and $x = 1 / 1024$, the recursively computed $g_1^{\mathrm{rec}}(x)$
  has strictly negative real part (specifically $2\sigma_2(x)/x^2 = \frac{5}{2x}(3\sinh x - x\cosh x - 2x) < 0$),
  whereas the NSBF series coefficient `slNsbfCosCoeff 1 (fun _ ↦ 1) x 1` satisfies
  `|(g₁(x)/x).re - x³/24| ≤ (5/9) x⁴` (`slNsbfCosCoeff_const_one_one_approx`), hence
  has strictly positive real part.

### 4. Missing Alternating Factor $(-1)^n$ in `(Eqsn)`, `RemarkEpsilon`, and `RemarkEpsilonAtDelta`

* **Source location**:
  * Section 2, `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`, lines 200–206.
  * Section 4.1, lines 347–356.
  * Section 4.2, lines 455–464 (`\label{RemarkEpsilonAtDelta}`, invoked in `algo_delta` and `algo_inv`).
* **Source statement**: $\omega(x) = \sum_{n=0}^\infty \frac{g_n(x)}{x} = \sum_{n=0}^\infty \frac{s_n(x)}{x}$
  where $\omega(x) = \frac{1}{2}\int_0^x q(t)\,dt$; correspondingly `RemarkEpsilon` / `IndDirect`
  and `RemarkEpsilonAtDelta` define the unsigned truncation indicators
  $\varepsilon_{1,N} = \lvert\sum_{n=0}^{N-1} g_n - \sum_{n=0}^{N-1} s_n\rvert$,
  $\varepsilon_{2,N} = \lvert\sum_{n=0}^{N-1} g_n/\zeta - \omega(\zeta)\rvert$,
  $\varepsilon_{3,N} = \lvert\sum_{n=0}^{N-1} s_n/\zeta - \omega(\zeta)\rvert$, and
  $\varepsilon_{1,N}(\delta) = \lvert\sum_{n=0}^{N-1} g_n(\delta) - \sum_{n=0}^{N-1} s_n(\delta)\rvert$
  and apply them without $(-1)^n$ as convergence indicators as $N \to \infty$.
* **Note**: Evaluating the Fourier–Legendre expansion
  $K(x, x s) = \sum_{k=0}^\infty \frac{\beta_k(x)}{x} P_k(s)$ at $s = 1$ (where $P_k(1) = 1$ and
  $K(x, x) = \omega(x)$) yields $\omega(x) = \sum_{m=0}^\infty \frac{\beta_{2m}(x)}{x} = \sum_{m=0}^\infty \frac{\beta_{2m+1}(x)}{x}$.
  In terms of the NSBF series coefficients $g_m(x) = (-1)^m \beta_{2m}(x)$ and
  $s_m(x) = (-1)^m \beta_{2m+1}(x)$ from `eq:PhiTrun` and `eq:STrn`, both series—and hence all
  truncation indicators $\varepsilon_{1,N}, \varepsilon_{2,N}, \varepsilon_{3,N}, \varepsilon_{1,N}(\delta)$—require
  the alternating factor $(-1)^m$:
  $$\omega(x) = \sum_{m=0}^\infty (-1)^m \frac{g_m(x)}{x} = \sum_{m=0}^\infty (-1)^m \frac{s_m(x)}{x}.$$
* **Amended declarations**: `Papers.arxiv_2507_16554.tendsto_signed_slNsbfCosCoeff_div_eq_omega`
  and `Papers.arxiv_2507_16554.tendsto_signed_slNsbfSinCoeff_div_eq_omega`
  (`NsbfConvergence.lean`), together with the corresponding signed indicator convergence theorems
  `tendsto_signed_slNsbfIndicator{1,2,3}_zero`.
* **Counterexamples**:
  * `Papers.arxiv_2507_16554.eqsn_cos_counterexample` and
    `Papers.arxiv_2507_16554.eqsn_sin_counterexample` (`ErrataCounterexamples.lean`) prove that
    for $L = 1$, $q(x) \equiv 1$, and $x = 1 / 1024$, neither the unsigned series
    $\sum_{m=0}^{N-1} g_m(x)/x$ nor $\sum_{m=0}^{N-1} s_m(x)/x$ converges to $\omega(x) = x / 2$:
    the odd-index $m = 1$ contribution creates a positive discrepancy of size $\approx x^3/12$
    (cosine) and $\approx x^3/20$ (sine) dominating the $O(x^4)$ remainder bound
    (`tail_cos_const_one_bound`, `tail_sin_const_one_bound`).
  * `Papers.arxiv_2507_16554.remarkEpsilon_indicator1_counterexample` (`ErrataCounterexamples.lean`)
    proves that for $L = 1$, $q(x) \equiv 1$, and $x = 1 / 1024$, the unsigned indicator
    `nsbfIndicator1 N (slNsbfCosCoeff 1 (fun _ ↦ 1) (1 / 1024)) (slNsbfSinCoeff 1 (fun _ ↦ 1) (1 / 1024))`
    does not tend to $0$ as $N \to \infty$ (the $m = 1$ difference yields a positive discrepancy
    of size $\approx x^3 / 30$).
  * `Papers.arxiv_2507_16554.remarkEpsilonAtDelta_counterexample` (`ErrataCounterexamples.lean`)
    proves that for the admissible refractive index $n(r) = (2r + 2048)^{-2}$ (constant
    transformed Liouville potential $p \equiv 1$ and $\delta = \frac{1}{2}\log(2050/2048) \in (0, 1/1000]$),
    `nsbfIndicator1AtDelta N (tepCosCoeff n) (tepSinCoeff n)` fails to tend to $0$ as $N \to \infty$.

### 5. Decimal Parameter Rounding in Example 2 (`exam2`)

* **Source location**: Section 5.1, `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`, lines 698–706.
* **Note**: The source writes $n_3(r) = (1 + 0.4292(r - 1))^2$ with claimed $\delta = \pi / 4$ and
  transformed potential $p_3(\zeta(r)) = -4.0714 / (1.3299 + r)^4$. Because $0.4292$ is a
  four-decimal rounding of $2(1 - \pi / 4) \approx 0.42920367\ldots$, the exact travel time for
  the rounded index `ex2Index3` is $\delta = 0.7854$ (`liouvilleDelta_ex2Index3`), differing
  from $\pi / 4$ by $< 2 \times 10^{-6}$ (`liouvilleDelta_ex2Index3_approx`), and the rounded
  potential coefficients match `-3 / (4 * 0.4292²)` and `0.5708 / 0.4292` within $10^{-4}$
  (`liouvillePotentialOfRadius_ex2Index3`, `ex2Index3_decimal_params_approx`). The exact
  $\delta = \pi / 4$ affine-square specialization `ex2Index3ExactPi` is also formalized alongside
  the decimal parameterization in `Examples.lean`.

## Source & Attribution

- **Title**: *Neumann series of Bessel functions in direct and inverse spherically symmetric transmission eigenvalue problems*
- **Author(s)**: Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis
- **Copyright**: Copyright © 2025 Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16554 (`arXiv:2507.16554v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

### Formalized mathematical results (under standard Lean axioms)

1. **Sturm–Liouville NSBF theory (Section 2)**: Equivalence between classical
   twice-differentiable solutions of `-y'' + q(x) y = ρ² y` on `[0, L]` (`0 < L`) and
   Carathéodory Sturm–Liouville pairs; unit Wronskian, `C¹[0, L]` regularity of the fundamental
   solutions `φ(ρ, x)`, `S(ρ, x)`, `T(ρ, x)` for `q ∈ L²(0, L)`, identity
   `T(ρ, x) = φ(ρ, L) S(ρ, x) - φ(ρ, x) S(ρ, L)`, Abel reduction of order at `ρ = 0`,
   base-case (`n = 0`) agreement of the recursive coefficient formulas, unconditional NSBF
   series convergence (`HasSum`) in both `ρ S` and removable-singularity `dslope` form, uniform
   horizontal-strip approximation estimates on `|Im ρ| ≤ C`, and the corrected alternating-sign
   series identities `∑_{m=0}^∞ (-1)^m g_m(x) / x = ∑_{m=0}^∞ (-1)^m s_m(x) / x = ω(x)`.
2. **3D radial reduction and Liouville transformation (Sections 1 & 3)**: Formulation of the
   interior transmission eigenvalue problem `(trD1)–(trD4)` on `D ⊂ ℝ³` and `(trB1)–(trB4)` on
   the unit ball `Metric.ball 0 1`; full `C²` radial lifting `radialTEPLift` and interior
   Helmholtz solution `radialHelmholtzBallSol` (including smoothness across `x = 0`); proof that
   `k` is a special transmission eigenvalue (`D₀(k) = 0`) if and only if `(trB1)–(trB4)` is solved
   by the canonical radial-lift / spherical-Helmholtz pair `(radialTEPLift (radialTEPSol n k),
   radialHelmholtzBallSol c k)` for some `c ≠ 0` (plus the PDE-to-ODE reduction
   `ode_of_laplacian_radialLift` for `C²` radial lifts); bijectivity and inverse derivatives of
   `ζ(r) = ∫_r^1 √(n(t)) dt` and `r(ζ)` under `C¹[0, 1] ∩ W^{2,2}(0, 1)` admissibility; `L²`
   integrability of `p(ζ)`; ODE uniqueness, `D₀(0) = 0`, conjugate symmetry `D₀(k*) = D₀(k)*`,
   entire analyticity of `D₀`, and the sign- and prefactor-corrected Proposition `CharEq`.
3. **Direct problem and Rouché approximation (Section 4.1)**: Explicit trigonometric/spherical-
   Bessel expansion of `D_{0,N}(k)` for `k ≠ 0` and at `k = 0`; truncation indicators
   `ε_{1,N}, ε_{2,N}, ε_{3,N}` and their convergence to `0` for the signed NSBF coefficients;
   Rouché's theorem on closed balls and null-homologous closed piecewise-`C¹` contours in open
   convex domains (`rouche_ball`, `rouche_contour`); horizontal-strip uniform approximation of
   `D₀` by `n(0)^{-1/4} D_{0,N}` and `n(0)^{1/4} D₀` by `D_{0,N}`, and eventual zero-count
   equality (`approxProp_ball_eventually_of_admissible`,
   `approxProp_contour_eventually_of_admissible`, `approxProp_rect_eventually_of_admissible`).
4. **Inverse problem algebraic systems and convergence (Section 4.2)**: Discrepancy indicator
   `ε_{1,N}(δ)` (unsigned divergence counterexample in `## Formalization Notes` §4 vs signed convergence),
   equivalence of `deltaLinearEq` with `D_{0,N}(k) = 0`, initial data `n₀, n₁` and
   recovery of `n(r(ζ))^{1/4}` in terms of `g₀(ζ), s₀(ζ)`, integral and algebraic Abel-formula
   inversion for `r(ζ)` (both general `n₁` and smooth-boundary `n'(1) = 0`), endpoint relations
   `S(0, δ) = n₀ n(0)^{1/4}`, `φ(0, δ) = n(0)^{1/4} (1 - n₀ n₁) / n₀`,
   `S(0, δ)(1 - n₀ n₁) = n₀² φ(0, δ)`, equivalence with `D_{0,N}(0) = 0`, reduced inverse
   linear system eliminating `g₀(δ)`, interior `T_N` linear system, unconditional verification of
   all recovery identities for every admissible `n`, and uniform convergence to `0` of the
   discrete residuals evaluated at true NSBF coefficients.
5. **Analytical examples and formalization notes disproofs (Section 5 & Section 2/3/4)**: Closed-form
   fundamental solutions for constant potentials `q ≡ c`; uniform refractive index `n ≡ c > 0`,
   exact `n ≡ 4` spectrum (`D₀(k) = -sinc(k) sin²(k)`, eigenvalue `k = π`, Rouché zero-count
   witnesses on `Metric.ball π (1 / 2)` and `Rectangle (2 - i/2) (4 + i/2)`); closed-form
   derivations for Examples 1–4 (`ex1Index`, `ex2Index1`, `ex2Index2`, `affineSqIndex`, `ex2Index3`,
   `ex2Index3ExactPi`, `ex3Index`, `ex4Index`, including `1 < δ < 1.18` in Example 3 and `δ = 1` in
   Example 4); and explicit compiling counterexamples to source formula discrepancies (`## Formalization Notes`).

### Outside theorem scope

* Finite-precision MATLAB / Mathematica numerical experiments, grid discretizations, least-squares
  linear solves, argument-principle contour subdivisions, spline root-finding plots, and empirical
  tables in Algorithms `algo_dir`, `algo_delta`, `algo_inv`, `algo_sc` and Examples 5–13
  (Figures 1–20, Tables 1–6) are floating-point computational demonstrations rather than
  mathematical theorems; the exact continuous equations, linear-system equivalences, and
  asymptotic residual convergence underlying those algorithms are proved formally.
* External historical remarks cited for context in Sections 1, 3, and 4 (such as general
  multi-dimensional uniqueness/discreteness surveys, the McLaughlin–Polyakov eigenvalue asymptotic
  formula `aformula`, and the Colton–Leung–Meng zero-density formula `aformula2` when
  `n(1) ≠ 1, δ ≠ 1`) are cited background rather than results derived in the paper.

## Module Map

* [`Papers/arxiv_2507_16554.lean`](Papers/arxiv_2507_16554/): Root barrel module exporting all
  twelve submodules.
* [`Defs.lean`](Papers/arxiv_2507_16554/Defs.lean): Classical Sturm–Liouville predicates, NSBF kernels/partial sums,
  recursive NSBF procedure, `IsAdmissibleRefractiveIndex`, Liouville maps, `D₀(k)`, and
  `D_{0,N}(k)`.
* [`SturmLiouvilleBasis.lean`](Papers/arxiv_2507_16554/SturmLiouvilleBasis.lean): Carathéodory basis equivalence,
  Wronskians, `C¹[0, L]` regularity, Abel reduction at `ρ = 0`, and `n = 0` recursion check.
* [`LiouvilleTransform.lean`](Papers/arxiv_2507_16554/LiouvilleTransform.lean): Bijectivity of `ζ(r)` and `r(ζ)`,
  `L²` potential integrability, ODE uniqueness, `D₀(0) = 0`, entire analyticity, and the
  corrected Proposition `CharEq`.
* [`RadialReduction.lean`](Papers/arxiv_2507_16554/RadialReduction.lean): 3D PDE `(trD1)–(trD4)` and `(trB1)–(trB4)` on
  `ℝ³`, equivalence between `D₀(k) = 0` and canonical radial-ansatz solvability, and PDE-to-ODE
  reduction.
* [`DirectProblem.lean`](Papers/arxiv_2507_16554/DirectProblem.lean): Expansions of `D_{0,N}(k)`, truncation indicators
  `ε_{1,N}, ε_{2,N}, ε_{3,N}`, Rouché's theorem on balls and contours, and `approxProp`.
* [`InverseProblem.lean`](Papers/arxiv_2507_16554/InverseProblem.lean): Linear systems for `δ`, Abel-formula coordinate
  inversion for `r(ζ)`, endpoint relations, reduced systems, and unconditional recovery proofs.
* [`NsbfConvergence.lean`](Papers/arxiv_2507_16554/NsbfConvergence.lean): Uniform horizontal-strip NSBF convergence and
  corrected alternating-sign identities `tendsto_signed_slNsbf{Cos,Sin}Coeff_div_eq_omega`.
* [`CharacteristicConvergence.lean`](Papers/arxiv_2507_16554/CharacteristicConvergence.lean): Strip convergence of
  `tepApproxD0` and `tepApproxScaledD0`, eventual Rouché zero-count equality on balls, contours,
  and rectangles, and inverse residual convergence.
* [`Examples.lean`](Papers/arxiv_2507_16554/Examples.lean): Constant-potential solutions, uniform `n ≡ c > 0`, concrete
  ball/rectangle/contour Rouché witnesses for `n ≡ 4`, and Section 5.1 analytical Examples 1–4.
* [`LegendreIbpBounds.lean`](Papers/arxiv_2507_16554/LegendreIbpBounds.lean): Three-step Legendre integration-by-parts
  and Bernstein-series estimates.
* [`ConstOneKernelBounds.lean`](Papers/arxiv_2507_16554/ConstOneKernelBounds.lean): Exact Goursat Picard iterates and
  sharp `q(x) ≡ 1` NSBF coefficient tail bounds on `[0, 1]`.
* [`ErrataCounterexamples.lean`](Papers/arxiv_2507_16554/ErrataCounterexamples.lean): Compiling counterexamples under all
  standing assumptions for each formula discrepancy documented in `## Formalization Notes`.
