# Semi-Orthogonal Tribonacci Wavelets and Nonlinear Singular BVPs (`arXiv:2506.14814v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, wavelet constructions, quasilinearization and
collocation methodology, convergence analysis, and benchmark boundary value problems of:

> Ankita Yadav and Amit K. Verma, *"Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of
> Nonlinear Singular BVPs Arising in a Chemical Reaction"*, `arXiv:2506.14814v1` (2025).

## Source & Attribution

- **Title**: *Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of Nonlinear Singular BVPs Arising in a Chemical Reaction*
- **Author(s)**: Ankita Yadav, Amit K. Verma
- **Copyright**: Copyright © 2025 Ankita Yadav, Amit K. Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14814 (`arXiv:2506.14814`, formalized version `arXiv:2506.14814v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical vs. empirical numerical content**: Every mathematical definition, differential
  operator, wavelet family, Gram projection, quasilinearization theorem, collocation discretization,
  convergence theorem, error functional, and benchmark differential equation across Sections 1–5 of
  `arXiv:2506.14814v1` is formalized on canonical Mathlib spaces (`MeasureTheory.Lp ℝ 2 volume`,
  `lp (fun _ : ℤ × ℤ ↦ ℝ) 2`, `Polynomial ℝ`, `Matrix`, `intervalIntegral`, `deriv`, and
  `iteratedDeriv`). Empirical floating-point timings and numerical tables produced in Mathematica
  11.3 and MATLAB `bvp4c` (`Tables 1–10` and `Figures 3.1–3.2`) are not re-executed as floating-point
  benchmarks; instead, all six test problems in Section 5 are verified analytically via closed-form
  exact solutions, sharp a priori maximum-principle bounds (for Example 5.3, where no closed-form
  solution exists), singular-perturbation boundary-layer asymptotics (for Example 5.6), and concrete
  instantiations of the quasilinearization and SOTW convergence theorems.
- **Statement discrepancies**: Three minor notation, display, and proof-step discrepancies in
  `arXiv:2506.14814v1` are documented with counterexamples and repaired statements in
  [Formalization Notes](#formalization-notes) below.

## Section-to-Module Mapping

| Paper Section (`arXiv:2506.14814v1`) | Lean Module | Mathematical Content |
| :--- | :--- | :--- |
| Section 1 & Subsection 2.1 | `Papers/arxiv_2506_14814/Preliminaries.lean` | Conductive–Arrhenius thermal balance (`arrheniusRate`, `thermal_balance_arrhenius`), Chambre's Poisson–Boltzmann operator (`poissonBoltzmannOp`), general nonlinear singular BVP predicates (`singularBVPOp`, `IsDirichletSingularBVPSol`, `IsRobinSingularBVPSol`), Tribonacci sequence (`tribonacciSeq`), irrationality and ratio limit of the Tribonacci constant (`tribonacciConst`, `irrational_tribonacciConst`, `tendsto_tribonacciSeq_ratio`), and monicity, degree growth, positivity, and linear independence of the Tribonacci polynomials (`tribonacciPoly`, `linearIndependent_tribonacciPoly`). |
| Subsection 2.2 & Subsubsection 2.2.1 | `Papers/arxiv_2506_14814/WaveletFoundations.lean` | Dyadic dilation–translation atoms on $L^2(\mathbb{R})$ (`waveletAtom`), orthogonal wavelets (`IsOrthogonalWavelet`), R-functions (`IsRFunction`), unique biorthogonal Riesz dual bases (`existsUnique_rieszDualFamily`), dual wavelets (`IsDualWavelet`, `IsWavelet`), and semi-orthogonal wavelets (`IsSemiOrthogonalWavelet`), instantiated on the Haar mother wavelet (`haarMotherWavelet`) and scaled Haar Riesz wavelet (`scaledHaarWavelet`). |
| Section 3 & Subsection 3.1 | `Papers/arxiv_2506_14814/TribonacciWavelet.lean` | Tribonacci normalization constants (`tribonacciNormSq`, `normTribonacciPoly`), semi-orthogonal Tribonacci wavelets (`sotwWavelet`), inter-subinterval orthogonality and unit $L^2[0, 1]$ norm, explicit $k = 3, M = 3$ basis formulas, positive-definite Gram matrix (`sotwGramMatrix_posDef`), normal-equation projection $B = G D^{-1}$ (`sotwCoeffVec`, `sotwApprox`), unique $L^2[0, 1]$ best approximation (`integral_sub_sotwApprox_sq_le`), and continuous $L^2[0, 1]$ test functions $\frac{\sin t}{t}$ (`sincTestFun`) and $t \log t$ (`entropyTestFun`). |
| Subsection 4.1 (Theorem 4.1) | `Papers/arxiv_2506_14814/Quasilinearization.lean` | Bellman–Kalaba quasilinearized right-hand side (`quasilinearRHS`) and singular linear operator (`quasilinearBVPOp`), iterative step and sequence predicates (`IsDirichletQuasilinearSeq`, `IsRobinQuasilinearSeq`), fixed-point equivalences, second-order Taylor expansions on unordered intervals, and the Dirichlet and Neumann–Robin quasilinearization theorems (`quasilinearization_dirichlet`, `quasilinearization_robin`). |
| Subsection 4.2, Definition 5.1 & Subsection 5.1 | `Papers/arxiv_2506_14814/Collocation.lean` | First- and second-order SOTW integral operators (`sotwInt1`, `sotwInt2`, `sotwInt2_eq_cauchy_integral`), midpoint collocation nodes $t_l = \frac{2l - 1}{2^k M}$ avoiding dyadic breakpoints (`collocationNode`, `collocationNode_ne_dyadic`), boundary-adapted Dirichlet and Robin SOTW trial candidates and $(2^{k-1} M) \times (2^{k-1} M)$ collocation linear systems (`dirichletCollocationMatrix`, `robinCollocationMatrix`), discrete and uniform error metrics (`maxAbsErrorOnGrid`, `maxAbsErrorIcc`, `maxResErrorOnGrid`), and iterative SOTWQCM quadratic collocation residual bounds (`maxResErrorOnGrid_le_of_dirichletSOTWQCMSeq`, `maxResErrorOnGrid_le_of_robinSOTWQCMSeq`). |
| Subsection 4.3 (Theorem 4.2) | `Papers/arxiv_2506_14814/Convergence.lean` | Antiderivative integral bounds and universal estimate $\lvert P^2\mathcal{W}_{n,m}(t)\rvert \le 2^{(1-k)/2} t$ (`abs_sotwInt2_le_two_rpow_mul`), $O(4^{-k})$ Lipschitz $L^2[0, 1]$ convergence rate (`integral_sub_sotwApprox_sq_le_of_lipschitz`), unconditional $L^2[0, 1]$ convergence of `sotwApprox` (`tendsto_integral_sub_sotwApprox_sq_atTop`, `tendsto_integral_sub_sotwApprox_sq_prod`), and uniform and $L^2[0, 1]$ convergence of the twice-integrated SOTW approximations (`ivpSOTWApprox`, `dirichletSOTWApprox`, `robinSOTWApprox`, `sotw_convergence_of_bounded_iteratedDeriv_two`). |
| Section 5 (Examples 5.1–5.6) | `Papers/arxiv_2506_14814/NumericalExamples.lean` | Exact solutions and quasilinearization instantiations for the index-5 Lane–Emden stellar equation (`laneEmdenFiveSol`), cylindrical thermal explosion (`cylindricalExplosionSol`), shallow membrane cap with sharp a priori bounds $1/2 \le s(t) \le 1$ (`shallowMembraneBVPSol_mem_Icc`), third-order nonlinear Emden–Fowler equations of the first and second kinds (`efteFirstKindSol`, `efteSecondKindSol`), and linear singular perturbation with outer limit $s_\varepsilon(t) \to t$ and boundary-layer slope blow-up $s'_\varepsilon(0) \to -\infty$ as $\varepsilon \to 0^+$ (`singularPerturbSol`, `tendsto_singularPerturbSol_outer`, `tendsto_deriv_singularPerturbSol_zero`). |
| Paper Umbrella | `Papers/arxiv_2506_14814.lean` | Re-exports all seven modules under `namespace Papers.arxiv_2506_14814`. |

## Formalization Notes

Three minor notation, display, and proof-step discrepancies were encountered in the compiled source
of `arXiv:2506.14814v1` (`NonOWCM_AY_2025.tex`). None of the main theorems or benchmark solutions of
the paper are invalidated: in each case we verify a concrete counterexample on genuine mathematical
carriers satisfying all standing assumptions of the paper and prove the repaired statement under
standard Lean axioms.

### 1. Dual-Wavelet Overline Notation vs. Complex Conjugation (Section 2.2.1)

- **Compiled source location (`arXiv:2506.14814v1`)**: `NonOWCM_AY_2025.tex`, Subsubsection 2.2.1,
  Equations (9)–(12) (lines 206–226), following Chui (1992).
- **Discrepancy**: In Chui's biorthogonal Riesz-wavelet framework, a Riesz wavelet
  $\psi \in L^2(\mathbb{R})$ admits a biorthogonal dual wavelet $\tilde{\psi} \in L^2(\mathbb{R})$
  generating the dual basis $\tilde{\mathcal{W}}_{j,k}(t) = 2^{j/2}\tilde{\psi}(2^j t - k)$, so
  every $g \in L^2(\mathbb{R})$ expands as
  $g = \sum_{j,k} \langle g, \mathcal{W}_{j,k}\rangle \tilde{\mathcal{W}}_{j,k}
     = \sum_{j,k} \langle g, \tilde{\mathcal{W}}_{j,k}\rangle \mathcal{W}_{j,k}$.
  In `arXiv:2506.14814v1`, $\tilde{\psi}$ is typeset as $\overline{\psi}$, while Equation (9)
  (line 208) defines $\overline{\mathcal{W}_{j,k}(t)} :=
  \overline{2^{j/2}\mathcal{W}(2^j t - k)}$ (complex conjugation of the primary atom) and Equations
  (11)–(12) (lines 221–225) write the coefficients of a general
  (possibly non-orthogonal) wavelet expansion $g = \sum_{j,k} \rho_{j,k}\mathcal{W}_{j,k}$ as
  $\rho_{j,k} = \langle g, \mathcal{W}_{j,k}\rangle$ rather than
  $\rho_{j,k} = \langle g, \tilde{\mathcal{W}}_{j,k}\rangle$. For a real-valued non-orthonormal
  Riesz wavelet, complex conjugation fixes $\psi$, whereas the unique biorthogonal dual wavelet
  $\tilde{\psi}$ differs from $\psi$.
- **Lean counterexample (`WaveletFoundations.lean`)**: `scaledHaarWavelet`
  ($\psi = 2\psi_{\mathrm{Haar}} \in L^2(\mathbb{R})$) is a genuine semi-orthogonal Riesz wavelet
  with frame bounds $C = D = 4$ (`isSemiOrthogonalWavelet_scaledHaarWavelet`,
  `isRFunction_scaledHaarWavelet`) and unique dual wavelet
  $\tilde{\psi} = \frac{1}{2}\psi_{\mathrm{Haar}}$ (`isDualWavelet_scaledHaarWavelet`).
  `Papers.arxiv_2506_14814.scaledHaarMotherWavelet_not_selfDual` proves that $\psi$ is not
  self-dual (`¬ IsDualWavelet scaledHaarWavelet scaledHaarWavelet`) and that expanding
  $g = \psi_{\mathrm{Haar}}$ with un-dualized coefficients
  $\langle g, \mathcal{W}_{j,k}\rangle\mathcal{W}_{j,k}$ converges in $L^2(\mathbb{R})$ to
  $4\psi_{\mathrm{Haar}} \neq \psi_{\mathrm{Haar}}$.
- **Repaired formalization (`WaveletFoundations.lean`)**: `existsUnique_rieszDualFamily`,
  `IsDualWavelet`, `IsDualWavelet.eq_of_isDualWavelet`, and
  `hasSum_dualWaveletSeries_scaledHaarWavelet` formalize the biorthogonal dual wavelet $\tilde{\psi}$
  independently of complex conjugation and establish exact $L^2(\mathbb{R})$ series reconstruction.

### 2. Typographical Slips in the Explicit `k = 3, M = 3` SOTW Basis Display (Section 3)

- **Compiled source location (`arXiv:2506.14814v1`)**: `NonOWCM_AY_2025.tex`, Section 3,
  unnumbered array display (lines 344–430), illustrating Equation (13) (lines 254–268) for
  resolution $k = 3$ and polynomial order bound $M = 3$.
- **Discrepancy**: Evaluating the general SOTW definition
  $\mathcal{W}_{n,m}(t) = 2^{(k-1)/2} z_m^{-1/2} T_m(2^{k-1} t - n + 1)$ on
  $[(n-1)/2^{k-1}, n/2^{k-1})$ at $k = 3$ ($2^{k-1} = 4$, $2^{(k-1)/2} = 2$) with $T_1(y) = y$
  ($z_1 = 1/3$) and $T_2(y) = y^2$ ($z_2 = 1/5$) reveals two typographical slips in the twelve-entry
  display:
  1. $\mathcal{W}_{1,1}(t)$ on $[0, 1/4)$ is printed as the constant $8\sqrt{3}$ (line 356), omitting
     the factor $t$ from $2 \cdot \sqrt{3} \cdot (4t) = 8\sqrt{3}\,t$.
  2. $\mathcal{W}_{3,2}(t)$ on $[1/2, 3/4)$ is printed as $2\sqrt{5}(4t - 1)^2$ (line 405), retaining
     the $n = 2$ shift $4t - 1$ instead of $4t - 3 + 1 = 4t - 2$.
- **Lean counterexamples (`TribonacciWavelet.lean`)**:
  - `Papers.arxiv_2506_14814.sotwWavelet_three_one_one_ne_const` proves
    `sotwWavelet 3 1 1 (1 / 8) = Real.sqrt 3` at $t = 1/8 \in [0, 1/4)$, which differs from
    $8\sqrt{3}$.
  - `Papers.arxiv_2506_14814.sotwWavelet_three_three_two_ne_misprint` proves
    `sotwWavelet 3 3 2 (1 / 2) = 0` at $t = 1/2 \in [1/2, 3/4)$, which differs from
    $2\sqrt{5}(4 \cdot \frac{1}{2} - 1)^2 = 2\sqrt{5}$.
- **Repaired formalization (`TribonacciWavelet.lean`)**: `sotwWavelet_three_one_one` and
  `sotwWavelet_three_three_two` derive the exact formulas directly from `sotwWavelet` ($8\sqrt{3}\,t$
  on $[0, 1/4)$ and $2\sqrt{5}(4t - 2)^2$ on $[1/2, 3/4)$), alongside the remaining ten entries of
  the $k = 3, M = 3$ basis.

### 3. Intermediate Steps in the Convergence Proof of Theorem 4.2 (Section 4.3)

- **Compiled source location (`arXiv:2506.14814v1`)**: `NonOWCM_AY_2025.tex`, Subsection 4.3,
  proof of Theorem 4.2 (Equations (38)–(40) and unnumbered displays on lines 596–665).
- **Discrepancy**: Theorem 4.2 (line 580) itself is mathematically sound, as is
  convergence of the twice-integrated SOTW approximation $s_{k,M} \to s$. However, four intermediate
  steps in the printed proof carry over formulas from orthogonal/monomial wavelet bases that do not
  hold verbatim for semi-orthogonal Tribonacci wavelets:
  1. Line 620 (and line 634) substitutes the monomial derivative relation
     $T_m(y) = \frac{T'_{m+1}(y)}{m + 1}$. Because $T_3(y) = y^4 + y^2 + 1$ has degree $4$ while
     $T_2(y) = y^2$, we have $\frac{T'_3(y)}{3} = \frac{4y^3 + 2y}{3} \neq y^2$.
  2. Line 624 asserts a constant $\theta \in \mathbb{R}$ with $\int_0^1 T'_{m+1}(y)\,dy = \theta$,
     and line 662 factors $\theta^4$ outside $\sum_{m = M}^\infty$. In fact
     $\int_0^1 T'_{m+1}(y)\,dy = T_{m+1}(1) - T_{m+1}(0)$ grows unboundedly as $m \to \infty$.
  3. Equation (38) (line 597) writes the truncation error $s(t) - s_{k,M}(t)$
     at fixed resolution $k$ as a double tail $\sum_{n = 2^k}^\infty \sum_{m = M}^\infty \rho_{n,m}
     P^2\mathcal{W}_{n,m}(t)$. For every $k \ge 1$ and $n \ge 2^k$, the support interval
     $[(n-1)/2^{k-1}, n/2^{k-1})$ lies in $[1, \infty)$, so $P^2\mathcal{W}_{n,m}(t) = 0$ identically
     on $[0, 1]$ even when $s - s_{k,M} \neq 0$.
  4. Lines 631–636 write the SOTW expansion coefficient $\rho_{n,m}$ directly as the raw inner
     product $\int_{(n-1)/2^{k-1}}^{n/2^{k-1}} h(t)\mathcal{W}_{n,m}(t)\,dt$, omitting the
     intra-subinterval Gram-matrix inverse $B = G D^{-1}$ from Section 3.1 (and line 662 writes
     $z_n$ in place of $z_m$).
- **Lean counterexamples (`Convergence.lean`)**:
  - `Papers.arxiv_2506_14814.tribonacciPoly_two_ne_derivative_three_div` proves
    $T_2(1) = 1 \neq 2 = T'_3(1)/3$ and
    $\int_0^1 T_2(y)\,dy = \frac{1}{3} \neq \frac{2}{3} = \int_0^1 \frac{T'_3(y)}{3}\,dy$.
  - `Papers.arxiv_2506_14814.not_exists_bound_integral_derivative_tribonacciPoly` proves that no
    uniform real bound $\theta$ satisfies $\forall m \in \mathbb{N},\; \int_0^1 T'_{m+1}(y)\,dy \le \theta$.
  - `Papers.arxiv_2506_14814.ivpSOTWError_cubic_ne_zero_and_tail_zero` shows on the smooth profile
    $s(t) = t^3 / 6$ ($h(t) = s''(t) = t$, $|h(t)| \le 1$ on $[0, 1]$) at $k = 1, M = 1$ that
    $s(1/2) - s_{1,1}(1/2) = -1/24 \neq 0$ while $P^2\mathcal{W}_{n,m}(t) = 0$ for all $n \ge 2^1$
    and $t \in [0, 1]$.
  - `Papers.arxiv_2506_14814.sotwCoeff_const_one_ne_inner` shows on $s(t) = t^2 / 2$
    ($h(t) = s''(t) = 1$, $|h(t)| \le 1$ on $[0, 1]$) at $k = 1, M = 2$ that the true Gram-inverse
    coefficient satisfies $\rho_{1,1} = 0$, whereas
    $\int_0^1 1 \cdot \mathcal{W}_{1,1}(t)\,dt = \frac{\sqrt{3}}{2} \neq 0$.
- **Repaired formalization (`Convergence.lean`)**:
  - `abs_sotwInt2_le_two_rpow_mul` establishes the polynomial-order-independent bound
    $|P^2\mathcal{W}_{n,m}(t)| \le 2^{(1-k)/2} t$ for all $1 \le n \le 2^{k-1}$, $m \in \mathbb{N}$,
    and $t \in [0, 1]$ directly from unit $L^2[0, 1]$ normalization of $\hat{T}_m$.
  - `tendsto_integral_sub_sotwApprox_sq_atTop`, `tendsto_integral_sub_sotwApprox_sq_prod`,
    `integral_sub_sotwApprox_sq_le_of_lipschitz`, and
    `sotw_convergence_of_bounded_iteratedDeriv_two` prove Theorem 4.2 and both uniform and
    $L^2[0, 1]$ convergence of the twice-integrated SOTW approximations (`ivpSOTWApprox`,
    `dirichletSOTWApprox`, `robinSOTWApprox`) via the orthogonal-projection optimality of
    `sotwApprox` (`B = G D^{-1}`) over dyadic step subspaces.
