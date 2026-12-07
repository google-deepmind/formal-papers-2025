# Formalization of `arXiv:2501.18013v1` — *A comprehensive numerical investigation of a coupled mathematical model of neuronal excitability*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Burcu Gürbüz, Aytül Gökçe, and Mahmut Modanlı, *A comprehensive numerical
  investigation of a coupled mathematical model of neuronal excitability*
  ([arXiv:2501.18013v1](https://arxiv.org/abs/2501.18013), source `fhnbg.tex`)
- **Modules**: `Papers/arxiv_2501_18013/*.lean` (`Papers.arxiv_2501_18013`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
  `sorry` or custom axioms.
- **Scope**: Scoped, `sorry`-free formalization of the main analytical and numerical formulations in
  Sections 2–4 of `fhnbg.tex`:
  - **Formalized**: FHN vector field, Fréchet Jacobian, zero-current equilibrium classification,
    nonlinear local asymptotic stability, Hopf locus characterization (`Tr M = 0`, `Det M > 0`) and
    rigorous parameter enclosures (`HB₁`, `HB₂`, `I ∈ {0.05, 0.2, 0.6}`) at `a = 0.22`,
    `γ = 1.18`, `μ = 0.008`; Taylor collocation operational matrices, Cauchy-product polynomial
    expansion, square row-replaced collocation system (with unique `N = 1` and `N = 2` benchmark
    witnesses), and repaired uniform `L_∞([d, e])` convergence bound with Corollaries 2–3; and the
    1D discrete `L_{2,τ}` Hilbert-space norm, explicit Euler difference scheme, closed summation
    identities, and amended Theorem 4(i)–(ii) stability estimates (together with counterexamples
    and amended statements in `## Formalization Notes`).
  - **Outside formalized scope**: Nonlinear supercritical Hopf / first Lyapunov coefficient and
    periodic-orbit continuation via DDE-BIFTOOL (`fhnbg.tex:290-301`), full-interval parameter
    continuation across `I`, Kronecker block matrices `\overline{T}, \overline{\overline{T}}` and
    general degree-`N` collocation existence (`fhnbg.tex:380-397, 419`), and empirical MATLAB plots
    and floating-point tables (Figures 1–6 and Tables 1–2).

## Formalization Notes

The notes below record algebraic typos, omitted terms, and over-strong literal inequalities observed
in the compiled LaTeX source of Burcu Gürbüz, Aytül Gökçe, and Mahmut Modanlı, *A comprehensive
numerical investigation of a coupled mathematical model of neuronal excitability* (`arXiv:2501.18013v1`,
staged at `fhnbg.tex`), together with the corresponding
machine-checked counterexamples and amended theorems in `Papers/arxiv_2501_18013/`.

---

### 1. Sign of the `(1, 2)` Entry in the Jacobian Matrix `ℳ|_{E_*}` (Section 2.1, line 233)

- **Source location**: `fhnbg.tex`, Section 2.1, line 233 (`ℳ|_{E_*}`).
- **Note**: Line 233 writes `ℳ|_{E_*} = [[f'(v_*, a) / μ, +1 / μ], [1, -γ]]`, whereas
  the linearized system Eq. (5) (line 217) has `dψ₁/dt = (f'(v_*, a) ψ₁ - ψ₂)/μ`
  and the zero-current Jacobian `ℳ|_{(0,0)}` on line 251 correctly uses `-1 / μ`.
- **Lean witness & repair**:
  - Correct Jacobian and Fréchet derivative: `Papers.arxiv_2501_18013.fhnJacobian`,
    `Papers.arxiv_2501_18013.hasFDerivAt_fhnField` (`Model.lean`).
  - Counterexample: `Papers.arxiv_2501_18013.fhnJacobian_paperLine233_ne_hasFDerivAt` (`Model.lean`),
    showing the line-233 matrix differs from `hasFDerivAt_fhnField` on `(0, 1)` for all `μ > 0`.

### 2. Sign discrepancy in the Quadratic Eigenvalue Formula Eq. (7) (Section 2.1, line 239)

- **Source location**: `fhnbg.tex`, Section 2.1, Eq. (7), line 239.
- **Note**: Line 239 writes `2 λ_{1,2} = - Tr ℳ|_{E_*} ± √(Tr ℳ^2|_{E_*} - 4 Det ℳ|_{E_*})`
  with a negated trace term (`- Tr ℳ` instead of `+ Tr ℳ`) and `Tr(ℳ^2)` in place of `(Tr ℳ)^2`.
  For `(a, γ, μ) = (0.22, 1.18, 0.001)` at the resting state `(0, 0)`, the discriminant inside
  the square root is strictly positive (`Tr(ℳ^2) - 4 Det ℳ = 41362.9924 > 0`) and yields a
  positive real value `λ > 0` that is not an eigenvalue of `ℳ`. At the paper's benchmark
  parameters `(a, γ, μ) = (0.22, 1.18, 0.008)` (`Tr ℳ = -28.68 < 0`, `Det ℳ = 157.45 > 0`),
  `Tr(ℳ^2) - 4 Det ℳ = -122.1576 < 0`, so the complex square roots give `14.34 ± i √30.5394`
  with strictly positive real part `14.34` rather than roots of `Det(ℳ - λ I) = 0`.
- **Lean witness & repair**:
  - Exact complex characteristic roots: `Papers.arxiv_2501_18013.fhnJacobian_zero_hurwitz_trichotomy`,
    `Papers.arxiv_2501_18013.fhnHopf_purelyImaginary_eigenvalues` (`Model.lean`, `Bifurcation.lean`).
  - Counterexample (both real positive-discriminant `μ = 0.001` and complex `μ = 0.008`):
    `Papers.arxiv_2501_18013.fhnEigenvalue_paperLine239_counterexample` (`Model.lean`).

### 3. Over-Specific Remark on the Zero-Current Resting State (Section 2.1, line 257)

- **Source location**: `fhnbg.tex`, Section 2.1, lines 257–258.
- **Note**: Line 255 correctly notes that the zero-current resting point `(0, 0)` may be
  either a stable node or a stable spiral, whereas line 257 remarks that the unique resting point at
  `I = 0` is a stable node.
- **Lean witness & repair**:
  - Full classification: `Papers.arxiv_2501_18013.fhnJacobian_zero_hurwitz_trichotomy` (`Model.lean`).
  - Counterexample witness: `Papers.arxiv_2501_18013.fhnJacobian_zero_stableFocus_witness` (`Model.lean`),
    exhibiting `(a, γ, μ) = (0.22, 1.18, 0.1)` where `(1 - a)^2 < 4 / γ`, `(0, 0)` is the unique
    equilibrium, and its Jacobian has non-real complex conjugate eigenvalues (stable focus).

### 4. Missing `+ v²` Term and Sign/Block Mismatch in `[f(v, a)]` and Eq. (16) (Section 3.1, lines 371–372, 406–410)

- **Source location**: `fhnbg.tex`, Section 3.1, lines 371–372 and Eq. (16) (lines 406–410).
- **Note**: Line 367 expands `f(v, a) = -v^3 + v^2 + v^2 a - v a`, whereas lines 371–372
  write `[f(v, a)]` without the `+ v^2` term (`-v^3 + a v^2 - a v`). Eq. (16)
  propagates this omission, writes `+ (a / μ)` on the cubic block instead of `+ (1 / μ)` (when
  moving `(1 / μ)[f(v, a)]` to the LHS), writes `- (1 / μ) T A_2` instead of `+ (1 / μ) T A_2`,
  and uses row/column sizes for `Ā₁` and `A̿₁` that do not
  match the `(N+1)^2` and `(N+1)^3` inner block widths of `T̄` and `T̿`.
- **Lean witness & repair**:
  - Repaired Cauchy-product polynomial matrix identity: `Papers.arxiv_2501_18013.polyMulCoeff`,
    `Papers.arxiv_2501_18013.fhnNonlin_taylorApproxPoly_eq_sum`, and exact nodal collocation characterization
    `Papers.arxiv_2501_18013.isTaylorCollocationSolution_iff_fhnField` (`TaylorCollocation.lean`).
  - Counterexample: `Papers.arxiv_2501_18013.fhnNonlin_paperLine371_counterexample`
    (`TaylorCollocation.lean`), evaluating at `a = 0.22`, `v = 1/2` (`-0.18 ≠ +0.07`).

### 5. Missing `N + 1` / `ℓ¹` Norm Weight in Theorem 1 (Eq. (19) / Eq. (21), lines 433–436, 467)

- **Source location**: `fhnbg.tex`, Section 3.2, Theorem 1, Eq. (19) (lines 433–436) and Eq. (21) (line 467).
- **Note**: In the proof step Eq. (21), `|δ_n · ℓ|` is bounded by `‖δ_n‖_∞ · ‖ℓ‖_∞`
  instead of `‖δ_n‖_∞ · ‖ℓ‖_1 = (∑_{n=0}^N |t - c|^n / n!) max_{0 ≤ n ≤ N} |e_n(c)|` (or at most
  `(N + 1) · ‖ℓ‖_∞ · ‖δ_n‖_∞`). (Also, line 436 writes `l_n(c)` for `l_n(t) = (t - c)^n / n!`.)
- **Lean witness & repair**:
  - Repaired uniform `L_∞([d, e])` convergence theorem: `Papers.arxiv_2501_18013.taylorCollocation_error_bound`
    (`TaylorCollocation.lean`), proving both the sharp `ℓ¹` bound and the uniform `(N + 1) L` bound.
  - Counterexample: `Papers.arxiv_2501_18013.taylorCollocation_paperEqC1_counterexample`
    (`TaylorCollocation.lean`), taking `N = 1`, `[d, e] = [0, 1]`, `c = 0`, `t = 1`, `u(t) = 1 + t`,
    `u₁ ≡ 0`, where `|u(1) - u₁(1)| = 2 > 0 + 1 · 1 = 1`.

### 6. Over-Strong Corollary 3 Identification `u_N(t) = T_n(t)` (Section 3.2, lines 480–482)

- **Source location**: `fhnbg.tex`, Section 3.2, Corollary 3, lines 480–482.
- **Note**: Corollary 3 states that if `g(t)` and `u(t)` are `n`-th order differentiable,
  then the numerical Taylor collocation polynomial satisfies `u_N(t) = T_n(t)`. In general, a
  collocation polynomial `u_N` of degree `N` has nonzero coefficient errors
  `e_n(c) = u^{(n)}(c) - u_N^{(n)}(c) ≠ 0` unless exact Taylor coefficients are already prescribed
  (or `u` itself is a polynomial of degree `≤ N` matching the collocation equations).
- **Lean witness & repair**:
  - Amended statements (requiring `approxDeriv n = iteratedDeriv n u c`):
    `Papers.arxiv_2501_18013.taylorCollocation_exactCoeff_eq_taylor` and
    `Papers.arxiv_2501_18013.taylorCollocation_error_bound_of_exactCoeff` (`TaylorCollocation.lean`).
  - Counterexample: `Papers.arxiv_2501_18013.taylorCollocation_paperCorollary2_counterexample`
    (`TaylorCollocation.lean`), proving both existence of a degree-2 benchmark collocation
    solution `(a₁, a₂)` on `[0, 1]` and that for every `C^2` FHN ODE solution `(v, ω)` with
    `(v(0), ω(0)) = (0, -0.2)`, no degree-2 collocation solution can agree identically with
    `(T_2(v), T_2(ω))`.

### 7. Omitted Exponent `2` and Multi-Step Notation in Discrete Norm Eq. (22) (Section 4, lines 495–501)

- **Source location**: `fhnbg.tex`, Section 4, Eq. (22), lines 495–501.
- **Note**: Eq. (22) writes `‖φ^τ‖_{2τ} = (∑_{t ∈ W^τ} |φ^τ| τ₁ τ₂ ... τ_k)^{1/2}`,
  omitting the exponent `^2` on `|φ^τ|` and writing multi-dimensional grid steps `τ₁ τ₂ ... τ_k`
  for a 1D time-grid norm.
- **Formalization**: `Papers.arxiv_2501_18013.discreteL2τNorm` (`DifferenceScheme.lean`) uses the standard 1D
  discrete Hilbert-space norm `(∑_{m=0}^N (φ_m)^2 * τ)^{1/2}`, proved equal to `‖√τ • φ‖` on
  `EuclideanSpace ℝ (Fin (N + 1))` (`discreteL2τNorm_eq_euclidean_smul`).

### 8. Reversed Sign in `f_k` in the Proof of Theorem 4(i) (Section 4, line 549)

- **Source location**: `fhnbg.tex`, Section 4, line 549.
- **Note**: Line 549 writes `f_k = v_k(v_k - a)(v_k - 1)`, reversing the sign of
  `f(v, a) = v(a - v)(v - 1) = -v(v - a)(v - 1)` used in Eq. (1) (line 175) and
  Eq. (24) (line 520).
- **Lean witness**: `Papers.arxiv_2501_18013.fhnScheme_paperLine549_counterexample` (`DifferenceScheme.lean`).

### 9. Unjustified Step-Growth Bound and Dropped `k` Factor in Eqs. (28)–(29) (Section 4, lines 564–575)

- **Source location**: `fhnbg.tex`, Section 4, lines 564–575 (Eqs. (28)–(29)).
- **Note**: Lines 564–575 claim without proof that `f_k` and `ω_k` are increasing, set
  `max_{1 ≤ j ≤ k} ‖f_{j-1} - ω_{j-1}‖_H = 2/3 + 1/5 = 13/15` (whereas `max_{v ∈ [0,1]} |f(v,a)|`
  is much smaller than `2/3` and `|v_k|` is not constrained to `[0, 1]` under explicit Euler steps),
  and drop the factor `k` from `∑_{j=1}^k ‖f_{j-1} - ω_{j-1}‖_H` when passing from Eq. (27) to
  Eq. (29) (`‖v_k‖_H ≤ 13τ/(15μ) + k‖I‖_H`). Under the paper's own benchmark parameters
  `(a, γ, μ) = (0.22, 1.18, 0.008)` with `(v_0, ω_0) = (0, -0.2)` and `I = 0`, Eq. (29) fails
  at `k = 2` for `N = 10, τ = 1/10` (`|v_2| = 102.17 > 65/6`, and likewise in `L_{2,τ}`), as well as
  at `k = 5` for the fine step `τ = 0.00025` (`v_5 ≈ 0.0308 > 0.0271`).
- **Lean witness & repair**:
  - Repaired general stability identity and norm bound: `Papers.arxiv_2501_18013.fhnSchemeV_eq_sum`,
    `Papers.arxiv_2501_18013.fhnSchemeV_stability_norm`, `Papers.arxiv_2501_18013.fhnSchemeV_stability_L2tau`
    (`DifferenceScheme.lean`).
  - Counterexample: `Papers.arxiv_2501_18013.fhnSchemeV_paperEq48_counterexample` (`DifferenceScheme.lean`).

### 10. Omitted Step-Size Factor `τ` in Eq. (32) for `ω_2` (Section 4, line 585)

- **Source location**: `fhnbg.tex`, Section 4, Eq. (32), line 585.
- **Note**: Expanding Eq. (24) gives `ω_2 = -(1/5)(1 - γ τ)^2 + τ v_1`, whereas line
  585 omits `τ` on `v_1` and writes `-(1/5)(1 - γ τ)^2 + v_1` (while line 586 restores `τ` on `v_1`
  in `ω_3`).
- **Lean witness & repair**:
  - Exact general closed form for all `k`: `Papers.arxiv_2501_18013.fhnSchemeW_eq_sum` (`DifferenceScheme.lean`).
  - Counterexample: `Papers.arxiv_2501_18013.fhnSchemeW_paperEq49_counterexample` (`DifferenceScheme.lean`).

### 11. Omitted Initial-Condition Term `|1 - γ τ|^k ‖ω_0‖` in Theorem 4(ii) and Eq. (35) (Section 4, lines 535–536, 592–601)

- **Source location**: `fhnbg.tex`, Section 4, Theorem 4(ii) (lines 535–536) and Eq. (35)
  (lines 592–601).
- **Note**: In lines 592–601, the proof takes the absolute value of `-(1/5)(1 - γ τ)^k`,
  drops the factor `1/5`, and drops the resulting leading term `1` (from `1 + τ ∑ ‖v_j‖ ≤ τ ∑ ‖v_j‖`
  in lines 598–600). As a result, the stated inequality `‖ω_k‖_H ≤ τ ∑_{j=1}^{k-1} ‖v_j‖_H` fails
  whenever `ω_0 ≠ 0` and `(1 - γ τ)^k ≠ 0` (for example at `k = 1`, where the right-hand side sum
  over `1 ≤ j ≤ 0` is `0` while `|ω_1| = |(1 - γ τ)(-1/5)| > 0`).
- **Lean witness & repair**:
  - Amended Theorem 4(ii) retaining `|1 - γ τ|^k ‖ω_0‖ ≤ ‖ω_0‖` under `|1 - γ τ| ≤ 1`:
    `Papers.arxiv_2501_18013.fhnSchemeW_stability_norm`, `Papers.arxiv_2501_18013.fhnSchemeW_stability_L2tau`
    (`DifferenceScheme.lean`).
  - Counterexample: `Papers.arxiv_2501_18013.fhnSchemeW_paperThm2ii_counterexample` (`DifferenceScheme.lean`).

---

*(Routine informal notation such as floating-point rounding `HB₁ ≈ 0.1025`, `HB₂ ≈ 0.4963`,
`ω ≈ 11.12`, or standard parameter positivity assumptions `μ > 0`, `γ > 0`, `|1 - γ τ| ≤ 1` is not
listed above as a formalization note.)*

## Source & Attribution

- **Title**: *A comprehensive numerical investigation of a coupled mathematical model of neuronal excitability*
- **Author(s)**: Burcu Gürbüz, Aytül Gökçe, and Mahmut Modanlı
- **Source**: [https://arxiv.org/abs/2501.18013](https://arxiv.org/abs/2501.18013) (`arXiv:2501.18013v1`, 2025-01-29)
- **Copyright**: Copyright © 2025 Burcu Gürbüz, Aytül Gökçe, and Mahmut Modanlı (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2501_18013/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, equations, and theorems were translated into Lean 4 declarations with machine-checked proofs (and source statement discrepancies and repaired statements recorded in `## Formalization Notes`). Original paper source files are not redistributed here. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

1. **Model equations, zero-current equilibria, and stability at the resting state (`Model.lean`)**:
   - Defines the cubic FitzHugh–Nagumo activation `f(v, a) = v(a - v)(v - 1)` (`fhnNonlin`), the
     two-component smooth planar vector field `fhnField a μ γ I`, and its Jacobian matrix
     `fhnJacobian` (`hasFDerivAt_fhnField`).
   - Proves the zero-current equilibrium factorization `fhnSteady_zero_current_factor`, the full
     classification `fhnField_zero_current_eq_zero_iff`, extinction-state uniqueness when
     `(1 - a)^2 < 4 / γ` (`fhnField_zero_current_unique_eq_of_lt`), nonlinear local asymptotic
     stability of `(0, 0)` (`isLocallyAsymptoticallyStable_fhnField_zero`), and the complete
     stable-focus / stable-node eigenvalue trichotomy (`fhnJacobian_zero_hurwitz_trichotomy`).
2. **General-current equilibria, Hopf bifurcations, and benchmark regimes (`Bifurcation.lean`)**:
   - Introduces the equilibrium current curve `fhnSteadyCurrent a γ v = v / γ - f(v, a)`,
     proving strict monotonicity and global equilibrium existence/uniqueness whenever
     `γ * (a^2 - a + 1) < 3` (`existsUnique_fhnEquilibrium_of_mul_lt_three`).
   - Characterizes the Hopf bifurcation locus (`Tr ℳ = 0`, `Det ℳ > 0`)
     in `fhnHopfCondition_iff`, proves purely imaginary eigenvalues
     `±i √((1 - μ γ^2) / μ)` (`fhnHopf_purelyImaginary_eigenvalues`), and establishes stability
     outside (`fhnEquilibrium_stable_of_trace_neg`) and positive-real-part eigenvalues between the
     Hopf thresholds (`fhnEquilibrium_unstable_eigenvalues_of_trace_pos`).
   - Encloses both Hopf bifurcations (`HB₁` at `I ∈ (0.102, 0.103)`, `HB₂` at
     `I ∈ (0.496, 0.497)`, imaginary frequency `ω ∈ (11.11, 11.12)`) and certifies the dynamics,
     Jacobian trace/determinant signs, and characteristic eigenvalues at `I = 0.05` (stable focus),
     `I = 0.2` (unstable node), and `I = 0.6` (stable node) for the benchmark parameters
     `a = 0.22`, `γ = 1.18`, `μ = 0.008` (`benchmarkA`, `benchmarkGamma`, `benchmarkMu` with
     `*_def` lemmas).
3. **Taylor polynomial collocation and convergence (`TaylorCollocation.lean`)**:
   - Defines uniform collocation nodes `collocationNode`, truncated Taylor polynomials
     `taylorApproxPoly`, monomial row vectors `monomialRow`, the operational differentiation
     matrix `diffShiftMatrix`, the collocation matrix `collocationMatrix`, and Cauchy-product
     coefficients `polyMulCoeff`.
   - Proves operational differentiation identities (`monomialRow_mul_diffShiftMatrix`,
     `collocationMatrix_mulVec_eq`, `hasDerivAt_taylorApproxPoly`), the polynomial cubic matrix
     expansion `fhnNonlin_taylorApproxPoly_eq_sum`, exact equivalence between the square
     row-replaced collocation system `IsTaylorCollocationSolution` and evaluating `fhnField` /
     `collocationMatrix` along `(v_N, ω_N)` (`isTaylorCollocationSolution_iff_fhnField`,
     `isTaylorCollocationSolution_iff_collocationMatrix`), and unique benchmark solution
     `benchmark_taylorCollocation_N1_existsUnique`.
   - Proves the uniform `L_∞([d, e])` repaired convergence bound `taylorCollocation_error_bound`
     (identifying `exactTaylorPoly` with Mathlib's `taylorWithinEval` and applying Lagrange's
     Taylor remainder theorem), applies it to the `N = 1` benchmark collocation solution for any
     `C^2` pair matching the FHN initial data and ODE derivative at `t = 0`
     (`benchmark_taylorCollocation_N1_error_bound`), and proves amended Corollaries 2–3
     (`taylorCollocation_exact_on_poly`, `isTaylorCollocationSolution_of_poly_fhnField`,
     `taylorCollocation_exactCoeff_eq_taylor`, `taylorCollocation_error_bound_of_exactCoeff`).
4. **Explicit finite difference scheme and discrete stability (`DifferenceScheme.lean`)**:
   - Models the 1D discrete `L_{2,τ}` Hilbert-space norm `discreteL2τNorm` on
     `EuclideanSpace ℝ (Fin (N + 1))` (`discreteL2τNorm_eq_euclidean_smul`) and defines the
     coupled explicit Euler scheme (`fhnSchemeV`, `fhnSchemeW`).
   - Derives exact closed-form summation formulas (`fhnSchemeV_eq_sum`, `fhnSchemeW_eq_sum`) and
     proves the `|·|` and `L_{2,τ}` stability estimates (`fhnSchemeV_stability_norm`,
     `fhnSchemeV_stability_L2tau`, and the repaired `fhnSchemeW_stability_norm` /
     `fhnSchemeW_stability_L2tau` retaining `|1 - γ τ|^k ‖ω_0‖`).

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2501.18013v1`, `fhnbg.tex`) | Primary Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Model Eq. (1), Eq. (3), Eq. (5) | `Papers/arxiv_2501_18013/Model.lean` | `fhnNonlin`, `fhnField`, `fhnJacobian`, `hasFDerivAt_fhnField`, `fhnField_eq_zero_iff` |
| Sec. 2.1, `I = 0` equilibria & stability of `(0, 0)` (lines 242–258) | `Papers/arxiv_2501_18013/Model.lean` | `fhnSteady_zero_current_factor`, `fhnField_zero_current_eq_zero_iff`, `fhnField_zero_current_unique_eq_of_lt`, `isLocallyAsymptoticallyStable_fhnField_zero`, `fhnJacobian_zero_hurwitz_trichotomy` |
| Sec. 2.1–2.2, General `I` equilibrium curve & Hopf locus (lines 256–298) | `Papers/arxiv_2501_18013/Bifurcation.lean` | `fhnSteadyCurrent`, `strictMono_fhnSteadyCurrent`, `existsUnique_fhnEquilibrium_of_mul_lt_three`, `fhnHopfCondition_iff`, `fhnHopf_purelyImaginary_eigenvalues`, `fhnEquilibrium_stable_of_trace_neg`, `fhnEquilibrium_unstable_eigenvalues_of_trace_pos` |
| Sec. 2.1–2.2, Benchmark regimes (`a=0.22`, `γ=1.18`, `μ=0.008`, `I ∈ {0.05, 0.2, 0.6}`) | `Papers/arxiv_2501_18013/Bifurcation.lean` | `benchmark_existsUnique_equilibrium`, `benchmark_hopf_points`, `benchmark_I005_stableFocus`, `benchmark_I020_unstableNode`, `benchmark_I060_stableNode` |
| Sec. 3.1, Eqs. (10)–(18) (operational matrices & collocation) | `Papers/arxiv_2501_18013/TaylorCollocation.lean` | `collocationNode`, `taylorApproxPoly`, `monomialRow`, `diffShiftMatrix`, `collocationMatrix`, `collocationMatrix_mulVec_eq`, `polyMulCoeff`, `fhnNonlin_taylorApproxPoly_eq_sum`, `IsTaylorCollocationSolution`, `isTaylorCollocationSolution_iff_fhnField`, `benchmark_taylorCollocation_N1_existsUnique` |
| Sec. 3.2, Theorem 1 (Eq. (19)) & Corollaries 2–3 | `Papers/arxiv_2501_18013/TaylorCollocation.lean` | `exactTaylorPoly`, `taylorCollocation_error_bound`, `benchmark_taylorCollocation_N1_error_bound`, `taylorCollocation_exact_on_poly`, `isTaylorCollocationSolution_of_poly_fhnField`, `taylorCollocation_exactCoeff_eq_taylor`, `taylorCollocation_error_bound_of_exactCoeff` |
| Sec. 4, Grid `W^τ`, norm Eq. (22), scheme Eq. (24) | `Papers/arxiv_2501_18013/DifferenceScheme.lean` | `gridPoint`, `discreteL2τNorm`, `discreteL2τNorm_eq_euclidean_smul`, `fhnSchemeV`, `fhnSchemeW`, `fhnScheme_step_v`, `fhnScheme_step_w` |
| Sec. 4, Stability Theorem 4(i)–(ii), Eqs. (26)–(35) | `Papers/arxiv_2501_18013/DifferenceScheme.lean` | `fhnSchemeV_eq_sum`, `fhnSchemeV_stability_norm`, `fhnSchemeV_stability_L2tau`, `fhnSchemeW_eq_sum`, `fhnSchemeW_stability_norm`, `fhnSchemeW_stability_L2tau` |

## Building

```bash
lake build
```
