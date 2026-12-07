# Formalization of `arXiv:2510.20307v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every mathematical discrepancy documented below refers to the compiled LaTeX source of
Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, and Iakovos S. Venieris,
*"Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO Communications"*,
`arXiv:2510.20307v1` (`OutageProbabilityAndDMTforStackedRIS.tex`; line numbers below refer to compiled
source lines in `OutageProbabilityAndDMTforStackedRIS.tex`). Each item pairs the exact compiled
location in `arXiv:2510.20307v1` with compiling counterexamples proved on canonical carriers in
`Papers/arxiv_2510_20307/Counterexamples.lean` or
`Papers/arxiv_2510_20307/GradientDMTCounterexamples.lean` and the corresponding amended results
proved in the formalization.

---

### 1. Section III, Assumptions 1–3 and Theorems 1–2: Unbounded or Degenerate SIM Matrices `D` and `P`

- **Compiled Location**: Section III, Assumptions 1–3, Theorem 1, and Theorem 2.
- **Note**: Assumptions 2 and 3 impose spectral-norm upper bounds (`limsup ||R_R|| < ∞`,
  `limsup ||R_T|| < ∞`) and normalized-trace lower bounds (`liminf tr(R_T)/M > 0`,
  `liminf tr(R_R)/N > 0`) solely on the propagation spatial correlation matrices `R_R` and `R_T`,
  without imposing any spectral-norm or non-degeneracy bounds on the dual-SIM wave-domain
  matrices `D` and `P` (or their underlying diffraction matrices `U^k`, `W^l`). Consequently,
  Assumptions 1–3 do not guarantee bounded operator norms or positive normalized traces for the
  effective correlation matrices `R̄_R = D R_R D^H` and `R̄_T = P^H R_T P`, nor do they prevent
  `P = 0` or `D = 0`, under which `C(ρ) ≡ 0` deterministically and no standardization converges in
  distribution to `N(0, 1)`. (In addition, Assumption 1 writes `N_t / N_R` for `N_t / N_r` and
  Assumption 2 writes `N_R` for `N_r`.)
- **Counterexamples (`Papers/arxiv_2510_20307/Counterexamples.lean`)**:
  - `Papers.arxiv_2510_20307.assumptions123_zero_precoder_not_clt`: exhibits a dual-SIM
    architecture with `W₁ = 0` (`P k = 0`), `D k = I`, `R_R = R_T = I`, and feasible unit-modulus
    phases satisfying Assumptions 1–3 and all PSD hypotheses, yet for every `ρ > 0`, `β > 0`, and
    all sequences `c, s : ℕ → ℝ`, `(C(ρ) - c k) / s k` fails to converge in distribution to
    `N(0, 1)`.
  - `Papers.arxiv_2510_20307.assumptions123_unbounded_combiner_not_schedule`: exhibits
    `D k = (k + 1) • I`, `P k = I`, `R_R = R_T = I` satisfying Assumptions 1–3 while violating
    `ProbabilityTheory.IsKroneckerAsymptoticSchedule`.
- **Amended Results (`Papers/arxiv_2510_20307/MutualInformation.lean`)**:
  `isKroneckerAsymptoticSchedule_sim`, `sim_emi_detEquiv_tendsto`,
  `sim_emi_detEquiv_normalized_tendsto`, and `sim_mutualInfo_clt` restore uniform spectral-norm
  bounds `||D k|| ≤ C_D`, `||P k|| ≤ C_P` and uniform positive effective-trace lower bounds
  `c_D (tr(R_R)/N) ≤ tr(R̄_R)/N_r`, `c_P (tr(R_T)/M) ≤ tr(R̄_T)/N_t`.

---

### 2. Section III-A, Theorem 1 (lines 281–299): Negated Resolvents, Sign Discrepancies in `C̄(ρ)`, and Normalization Mismatch

- **Compiled Location**: Section III-A, Theorem 1 (lines 281–284, 290–293, and 296–299).
- **Note**: Theorem 1 defines the resolvents with an extraneous negative sign:
  `Q_r = (-ρ [I_{N_r} + δ(ρ) D R_R D^H])⁻¹` and
  `Q_t = (-ρ [I_{N_t} + (N_r/N_t) e(ρ) P^H R_T P])⁻¹`, while writing `e(-ρ)` and `δ(-ρ)` inside
  lines 281–284 and normalizing traces by `1 / N_r`, `1 / N_t`, and `N_r / N_t` (omitting path
  loss `β`) rather than by the Rayleigh channel variance scaling `1 / M` (`G̃ ~ CN(0, (β/M) I_N ⊗ I_M)`).
  For any `ρ > 0`, `δ ≥ 0`, and PSD `R̄_R`, the matrix `Q_r` is negative definite rather than
  positive definite, so lines 290–293 admit no positive solution `(δ(ρ), e(ρ))`, and the
  corresponding negated-resolvent scalar formula in lines 281–299 disagrees strictly with the true
  Kronecker deterministic equivalent.
- **Counterexamples (`Papers/arxiv_2510_20307/Counterexamples.lean`)**:
  - `Papers.arxiv_2510_20307.theorem1_unnegated_resolvent_negDef`: proves for every nonzero
    finite index set, every PSD `R̄_R`, `ρ > 0`, and `δ ≥ 0` that `-Q_r` is positive definite,
    `Q_r` is not positive semidefinite, and `(x^* ⬝ᵥ Q_r x).re < 0` for all `x ≠ 0`.
  - `Papers.arxiv_2510_20307.theorem1_isotropic_mismatch`: proves for all `n ≥ 1` at `ρ = 2` in
    the equal-dimension isotropic unitary regime that `paperThm1DetEquivIsotropic n 2` differs from
    `ProbabilityTheory.kroneckerDetEquiv 1 1 (1 / n) 2` with normalized absolute gap strictly
    greater than `1 / 5`.
- **Amended Results (`KroneckerFixedPoint.lean`, `MutualInformation.lean`)**:
  `ProbabilityTheory.kroneckerResolventR`, `ProbabilityTheory.kroneckerDetEquiv`,
  `sim_emi_detEquiv_tendsto`, `sim_emi_detEquiv_normalized_tendsto`, and
  `sim_emi_detEquiv_resolvent_char` use the positive resolvents `(I + ρ β f̃ R̄_R)⁻¹` and
  `(I + ρ β f R̄_T)⁻¹`, positive fixed-point pair `(f, f̃)`, and common scaling `α = 1 / M`.

---

### 3. Section III-A-1, Theorem 2 (line 318) and Appendix A (lines 667–672): Missing `ρ²` Factor in `V(ρ)`

- **Compiled Location**: Section III-A-1, Theorem 2 (line 318), and Appendix A (lines 667, 669, 672).
- **Note**: Theorem 2 and Appendix A state the asymptotic variance as
  `V(ρ) = -log(1 - γ γ̃)` instead of `-log(1 - ρ² γ γ̃)` (with effective SNR `ρ β` under path
  loss `β`). Omitting `ρ²` allows `1 - γ γ̃` to become strictly negative (making `-log(1 - γ γ̃)`
  undefined on `(0, ∞)`), whereas `1 - ρ² γ γ̃ ∈ (0, 1)` holds unconditionally under the
  canonical hypotheses. In addition, Appendix A uses `1 / N_t` instead of `1 / M` in lines 669–672
  and prints `R̄_R` instead of `R̄_T` in `f̃` on line 672.
- **Counterexamples (`Papers/arxiv_2510_20307/Counterexamples.lean`)**:
  - `Papers.arxiv_2510_20307.theorem2_variance_arg_nonpos_without_rho_sq`: for `1 × 1` channels
    with `D = P = 1`, `R_R = R_T = 100 • I`, `α = 1`, and `ρ = 1 / 10`, proves `1 - γ γ̃ < 0`
    while `0 < kroneckerVariance R̄_R R̄_T 1 (1 / 10)`.
  - `Papers.arxiv_2510_20307.theorem2_variance_missing_rho_sq_ne`: at `n = 1`, `R_R = R_T = 1`,
    `α = 1`, and `ρ = 2`, proves `-Real.log (1 - γ γ̃) ≠ kroneckerVariance 1 1 1 2`.
- **Amended Results (`KroneckerFixedPoint.lean`, `MutualInformation.lean`)**:
  `ProbabilityTheory.kroneckerVariance`, `ProbabilityTheory.sq_mul_kroneckerGamma_lt_one`,
  `sim_mutualInfo_clt`, and `sim_kroneckerVariance_char`.

---

### 4. Section III-B, Truncated SVD and Propositions 1–2 (lines 327–361): Rectangular Unitarity, Wrong Isotropic Quadratic, and Wrong Variance

- **Compiled Location**: Section III-B, lines 327–328 (truncated SVD), Proposition 1
  (lines 333–347, Eq. (22)), and Proposition 2 (lines 355–358).
- **Discrepancies**:
  1. Lines 327–328 take rectangular truncated-SVD matrices `P ∈ ℂ^{M × S}` and
     `D ∈ ℂ^{S × N}` (`S < M, N`) and claim `P P^H = I_M` and `D^H D = I_N` *"since they are
     unitary matrices"*. A rank-at-most-`S` matrix cannot satisfy `P P^H = I_M` (`D^H D = I_N`) when
     `S < M` (`S < N`); this identity holds only in the full square unitary regime `S = M = N`.
  2. Proposition 1 (Eq. (22)) replaces the canonical equal-dimension isotropic equation `ρ f₀² + f₀ - 1 = 0`
     (`α = 1 / n`) with `ρ δ² + (ρ + 2) δ - 1 = 0`, giving `δ = (-ρ - 2 + √(ρ² + 8ρ + 4)) / (2ρ)`
     and `M log(1 + 1/(ρ(1 + δ))) + N log(1 + δ) - δ/(1 + δ)`. For `M = N = 1, ρ = 1`, this
     disagrees with `kroneckerDetEquiv 1 1 1 1`, and as `ρ → 0⁺`, Proposition 1 diverges to `+∞`
     while the true deterministic equivalent converges to `0`.
  3. Proposition 2 writes `V(z) = -log(1 - (1 + ρ f)⁻¹ (z + f̃)⁻¹)` with `f = (1 + ρ f̃)⁻¹`,
     `f̃ = (1 + ρ f)⁻¹`, missing both the `ρ²` factor and the squares on the resolvent factors,
     and containing an undefined variable `z`.
- **Counterexamples (`Papers/arxiv_2510_20307/Counterexamples.lean`)**:
  - `Papers.arxiv_2510_20307.truncated_svd_unitary_impossible_of_lt`: proves
    `¬ ∃ P : Matrix (Fin 2) (Fin 1) ℂ, P * Pᴴ = 1` and
    `¬ ∃ D : Matrix (Fin 1) (Fin 2) ℂ, Dᴴ * D = 1`.
  - `Papers.arxiv_2510_20307.prop1_isotropic_mean_counterexample`: proves
    `paperProp1MI 1 1 1 ≠ kroneckerDetEquiv 1 1 1 1`, `Tendsto (paperProp1MI 1 1) (𝓝[>] 0) atTop`,
    and `Tendsto (fun ρ ↦ kroneckerDetEquiv 1 1 1 ρ) (𝓝[>] 0) (𝓝 0)`.
  - `Papers.arxiv_2510_20307.prop2_isotropic_variance_counterexample`: proves at `n = 1, ρ = 1`
    that `-Real.log (1 - (1 / (1 + 1 * f₀)) * (1 / (1 + f₀))) ≠ kroneckerVariance 1 1 1 1`.
- **Amended Results (`MutualInformation.lean`)**: `sim_isotropic_detEquiv_eq`,
  `sim_isotropic_emi_tendsto`, `sim_isotropic_variance_eq`, and `sim_isotropic_clt`.

---

### 5. Section IV-B, Algorithm 1: Projected Gradient Ascent vs. Outage Minimization

- **Compiled Location**: Section IV-B, Algorithm 1 (lines 422–431).
- **Note**: Problem `(P)` minimizes the approximated outage probability
  `f(φ, ψ) = Ξ((R - C̄(φ, ψ)) / √V(φ, ψ))`, and Section IV-B motivates gradient descent, yet
  Algorithm 1 specifies projected gradient **ascent** (`φ^{n+1} = P_{Φ_l}(φ^n + μ_n¹ ∇_{φ_l} f)`,
  `ψ^{n+1} = P_{Ψ_k}(ψ^n + μ_n² ∇_{ψ_k} f)`), which increases rather than decreases outage
  probability.
- **Counterexample (`Papers/arxiv_2510_20307/Counterexamples.lean`)**:
  `Papers.arxiv_2510_20307.algorithm1_ascent_worsens_outage` exhibits a valid `M = 2`,
  `N_t = N_r = N = L = K = 1` SIM architecture with PSD `R_T = !![2, 1; 1, 2]`, feasible phases
  `(φ₀, ψ₀)`, and step size `μ₁ > 0` such that `approxOutageObj ... pD < approxOutageObj ... φ₀ ψ₀`
  for `projGradDescentStep`, whereas `approxOutageObj ... φ₀ ψ₀ < approxOutageObj ... pA` for
  `projGradAscentStep`.
- **Amended Results (`Papers/arxiv_2510_20307/OutageOptimization.lean`)**: `projGradDescentStep`
  and `projGradDescentIter` (with manifold feasibility `isFeasibleSIMPhases_projGradDescentStep` and
  `isFeasibleSIMPhases_projGradDescentIter`).

---

### 6. Section IV-C, Proposition 3 (line 456): Missing Gaussian PDF Factor

- **Compiled Location**: Section IV-C, Proposition 3 (line 456).
- **Note**: While Appendix B (line 677) differentiates `f = Ξ(W)` via the
  chain rule factor `exp(-W² / 2) / √(2π)`, Proposition 3 line 456 drops this outer Gaussian PDF
  factor and reports only `∇_i W`.
- **Counterexample (`Papers/arxiv_2510_20307/Counterexamples.lean`)**:
  `Papers.arxiv_2510_20307.prop3_missing_gaussian_pdf_counterexample` proves on a `1 × 1`
  single-layer dual-SIM architecture (`φ = ψ = 1`, `α = ρ = 1`, `R = C̄(φ, ψ)`) that
  `Matrix.conjWirtingerGrad approxOutageObj ≠ Matrix.conjWirtingerGrad outageZScore`.
- **Amended Results (`Papers/arxiv_2510_20307/OutageGradients.lean`)**:
  `conjWirtingerGrad_approxOutageObj_tx`, `conjWirtingerGrad_approxOutageObj_tx_eq`,
  `conjWirtingerGrad_approxOutageObj_rx`, and `conjWirtingerGrad_approxOutageObj_rx_eq`.

---

### 7. Section IV-C, Lemma 1 (lines 467–492) and Appendix C (lines 687–804): Singular `K, B`, Wrong `dQ_t`, and Incorrect Mean-MI Gradient

- **Compiled Location**: Section IV-C, Lemma 1 (lines 467–492) and Appendix C (lines 687–804).
- **Discrepancies**:
  1. Lines 490–492 define `K = (I_{N_t} + (N_r/N_t) e (-ρ) R̄_T)⁻¹` and
     `B = (I_{N_r} + δ (-ρ) R̄_R)⁻¹` with `(-ρ)`, producing singular matrices (det `0`) when
     `(N_r/N_t) ρ e` or `ρ δ` equals a reciprocal eigenvalue of `R̄_T` or `R̄_R`.
  2. Appendix C line 741 writes `dQ_t = -Q_r d(Q_t⁻¹) Q_t` using `Q_r` instead of
     `Q_t` (non-conformable when `N_r ≠ N_t` and false even for `N_r = N_t`), and line 745 writes
     `d(Q_r⁻¹)` in place of `d(Q_t⁻¹)`.
  3. Because of sign discrepancies, dropped `(1/M)` / `(N_r/N_t)` scaling factors, and inconsistent trace
     coefficients, lines 479–482 yield the opposite sign for `∂e / ∂φ^{l*}`, and lines 467–471
     fail to match the true gradient `∇_{φ_l} C̄` (where by the envelope theorem
     the implicit `∂f/∂φ^{l*}` and `∂f̃/∂φ^{l*}` contributions cancel identically).
- **Counterexamples (`Papers/arxiv_2510_20307/GradientDMTCounterexamples.lean`)**:
  - `Papers.arxiv_2510_20307.lemma1_singular_resolvent_K_B`: at `ρ = 2` (`e = δ = 1/2`, `1 × 1`
    identity matrices), `invK = 0` and `invB = 0` (`det = 0`), whereas the true resolvent matrix
    `1 + 2 e R̄_T` is positive definite with determinant `2`.
  - `Papers.arxiv_2510_20307.lemma1_appC_dQt_wrong_matrix`: at `N_r = N_t = 2`,
    `R_R = !![1, 0; 0, 0]`, `R_T = I_2`, `α = ρ = 1`, proves `Q_r ≠ Q_t` and
    `-Q_r I Q_t ≠ -Q_t I Q_t`.
  - `Papers.arxiv_2510_20307.lemma1_literal_gradient_counterexample`: on `1 × 1` `arch11`
    (`R_R = R_T = 1, φ = ψ = 1, α = ρ = 1`), proves `trueGrad = f₀²`,
    `trueDf = -f₀³ / (1 + f₀²)`, `¬ paperLemma1Eq trueDf`, `paperLemma1Grad (f₀²) = 2 f₀² ≠ trueGrad`,
    and `paperLemma1Grad trueDf = 0 ≠ trueGrad`.
- **Amended Results (`Papers/arxiv_2510_20307/OutageGradients.lean`)**:
  `hasStrictFDerivAt_kroneckerDetEquiv_of_posSemidef` (the envelope theorem),
  `conjWirtingerGrad_simMeanMI_tx`, and `conjWirtingerGrad_simMeanMI_rx`.

---

### 8. Section IV-C, Lemma 2 (lines 505–527) and Appendix D (lines 812–884): Missing `ρ²`, Homogeneous Fixed-Point System, and Vanishing `γ̃` Gradients

- **Compiled Location**: Section IV-C, Lemma 2 (lines 505–527) and Appendix D (lines 812–884).
- **Discrepancies**:
  1. Lines 523–526 (and Appendix D lines 863, 883) omit the direct forcing terms
     `α tr(S² dR̄_R)` and `α tr(S̃² dR̄_T)` when differentiating `f` and `f̃`, leaving a homogeneous
     system whose unique solution whenever `ρ² γ γ̃ < 1` is `∇f = ∇f̃ = 0`, whereas all four
     fixed-point Wirtinger gradients are generically nonzero.
  2. Lines 512–518 drop/misstate direct terms and matrix powers (`S̃ R̄_T S̃` instead of
     `S̃ R̄_T S̃²`, factor `(1 - ρ)` in lines 512–514 canceling to `0` at `ρ = 1`, missing `S²` in
     line 509, swapped `f, f̃` in line 510, typos in lines 515–517, and forcing `∇γ̃ = 0` whenever
     lines 523/525 give `∇f = 0`), whereas the true `∇_{φ_l} γ̃` and `∇_{ψ_k} γ̃` are nonzero.
  3. Line 505 (and Appendix D line 812) omits `ρ²` in `∇_i V = (γ̃ ∇_i γ + γ ∇_i γ̃) / (1 - γ γ̃)`
     instead of `ρ² (γ̃ ∇_i γ + γ ∇_i γ̃) / (1 - ρ² γ γ̃)`.
- **Counterexamples (`Papers/arxiv_2510_20307/GradientDMTCounterexamples.lean`)**:
  - `Papers.arxiv_2510_20307.lemma2_homogeneous_system_forces_zero`: proves that lines 523–526
    force `df = 0` and `dft = 0` for all canonical `(R̄_R, R̄_T, α, ρ)`, while on `1 × 1` `arch11`
    all four true fixed-point gradients are nonzero.
  - `Papers.arxiv_2510_20307.lemma2_gammaT_tx_rx_nonzero`: proves on `1 × 1` `arch11` (`α = ρ = 1`)
    that `conjWirtingerGrad_kroneckerGammaT_tx ≠ 0` and `conjWirtingerGrad_kroneckerGammaT_rx ≠ 0`,
    whereas lines 512–514 and line 518 evaluate to `0`.
  - `Papers.arxiv_2510_20307.lemma2_variance_grad_missing_rho_sq`: proves at `R_R = R_T = 1`,
    `α = 1, ρ = 2` that line 505 equals `(1 / 5) ∇V ≠ ∇V`, and at `R_R = R_T = 100 • 1`,
    `α = 1, ρ = 1 / 10` that `1 - γ γ̃ < 0`, `(∇V).re > 0`, and `(paper505).re < 0`.
- **Amended Results (`Papers/arxiv_2510_20307/OutageGradients.lean`)**:
  `conjWirtingerGrad_kroneckerFixedPoint_fst_tx`, `conjWirtingerGrad_kroneckerFixedPoint_snd_tx`,
  `conjWirtingerGrad_kroneckerFixedPoint_fst_rx`, `conjWirtingerGrad_kroneckerFixedPoint_snd_rx`,
  `conjWirtingerGrad_kroneckerGammaR_tx`, `conjWirtingerGrad_kroneckerGammaT_tx`,
  `conjWirtingerGrad_kroneckerGammaR_rx`, `conjWirtingerGrad_kroneckerGammaT_rx`,
  `conjWirtingerGrad_simVarMI_tx`, and `conjWirtingerGrad_simVarMI_rx`.

---

### 9. Section V, Theorem 4 (line 552) and Appendix E (lines 889–927): Reversed DMT Threshold, False Positivity Claim for `(f', f̃')`, and Incorrect `V'(ρ)`

- **Compiled Location**: Section V, Theorem 4 (line 552), and Appendix E (lines 889–927).
- **Discrepancies**:
  1. Theorem 4 (line 552, and Appendix E lines 889–890) writes
     `d(w, ρ) = (z (d - w) / (w √(2π))) exp(-((d - w)² G²)/(2 w²)) G'(z) / Ξ((d - w) G / w)`.
     Under Definition 1 (`R(w) = w C̄ / q` with `q = min(M, N)`), the standardized
     threshold inside `Ξ` is `(R(w) - C̄) / √V = -((q - w) / q) G(ρ)`, not `+(d - w) G(z) / w`.
     Differentiating `-ρ ∂_ρ log Ξ(-((q - w)/q) G(ρ))` yields
     `d(w, ρ) = (ρ (q - w) / (q √(2π))) exp(-((q - w)² G²)/(2 q²)) G'(ρ) / Ξ(-((q - w)/q) G(ρ))`.
     Replacing `q = min(M, N)` by `w` and reversing the threshold sign sends `(1 - w) G / w → +∞`
     and collapses the formula at line 552 to `0` as `w → 0⁺`, whereas the true finite-SNR DMT
     converges to a strictly positive zero-multiplexing diversity gain `d₀ > 0`.
  2. Appendix E line 922 asserts that `(f', f̃')` forms *"the unique positive solution"* of
     lines 925–926. In fact both `f'(ρ)` and `f̃'(ρ)` are strictly negative for all canonical
     inputs (and lines 903–907, 925–926 retain the `-ρ` convention errors and notation typos
     `R̃_R`, `R̃_T`).
  3. Appendix E line 910 writes `V'(ρ) = (γ' γ̃ + γ γ̃') / (1 - γ γ̃)`, omitting both the `ρ²`
     factor and the product-rule term `2 ρ γ γ̃` from `d/dρ (-log(1 - ρ² γ γ̃)) = (2 ρ γ γ̃ + ρ² (γ' γ̃ + γ γ̃')) / (1 - ρ² γ γ̃)`.
     On isotropic channels `γ', γ̃' < 0`, so line 910 is strictly negative whereas `V'(ρ) > 0`.
- **Counterexamples (`Papers/arxiv_2510_20307/GradientDMTCounterexamples.lean`)**:
  - `Papers.arxiv_2510_20307.thm4_threshold_sign_and_zero_limit_counterexample`: on `1 × 1`
    isotropic channels as `w → 0⁺`, proves `(1 - w) G / w → +∞` and `paperThm4DMT 1 w 1 G G' → 0`,
    whereas `(rateOfMultiplexingGain 1 1 C̄ w - C̄) / √V → -G < 0` and
    `finiteSNRDiversityGain 1 1 1 1 1 w 1 → d₀ > 0`.
  - `Papers.arxiv_2510_20307.thm4_pointwise_mismatch`: at `M = N = 1, R_R = R_T = 1, α = ρ = 1`,
    `w = 1 / 10`, proves `paperThm4DMT 1 (1 / 10) 1 G G' < finiteSNRDiversityGain ...`.
  - `Papers.arxiv_2510_20307.thm4_appE_fixedPointDeriv_and_varianceDeriv_counterexample`: for
    every `n ≥ 1` and `ρ > 0` on `R̄_R = R̄_T = I_n, α = 1 / n`, proves
    `kroneckerFixedPointDerivFst < 0`, `kroneckerFixedPointDerivSnd < 0`,
    `(γ' * γ̃ + γ * γ̃') / (1 - γ * γ̃) < 0`, and `0 < kroneckerVarianceDeriv`.
- **Amended Results (`Papers/arxiv_2510_20307/FiniteSNRDMT.lean`)**:
  `kroneckerFixedPointDerivFst_neg`, `kroneckerFixedPointDerivSnd_neg`,
  `kroneckerFixedPointDeriv_linearSystem`, `hasDerivAt_kroneckerVariance`,
  `hasDerivAt_snrRatioG`, `finiteSNRDiversityGain_eq`, `simFiniteSNRDiversityGain_eq`,
  `finiteSNRDiversityGain_pos`, and `simFiniteSNRDiversityGain_isotropic_pos`.

## Source & Attribution

- **Title**: *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO Communications*
- **Author(s)**: Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris
- **Copyright**: Copyright © 2025 Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20307 (`arXiv:2510.20307v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization covering every mathematical definition, assumption, theorem, proposition, lemma, optimization problem, algorithm, finite-SNR diversity–multiplexing tradeoff (DMT) definition, and repaired appendix derivation in `arXiv:2510.20307v1`, together with compiling counterexamples backing every mathematical discrepancy documented in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/Probability/RandomMatrix/KroneckerFixedPoint.lean` — Resolvent carriers (`ProbabilityTheory.kroneckerResolventR`), spectral trace identities, coupled Kronecker fixed-point existence and uniqueness (`ProbabilityTheory.kroneckerFixedPoint`), stability parameters (`ProbabilityTheory.kroneckerGammaR`, `ProbabilityTheory.kroneckerGammaT`), stability denominator inequality (`ProbabilityTheory.sq_mul_kroneckerGamma_lt_one`), deterministic mutual information equivalent (`ProbabilityTheory.kroneckerDetEquiv`), asymptotic variance (`ProbabilityTheory.kroneckerVariance`), and isotropic closed-form reductions (`ProbabilityTheory.isotropicKroneckerFactor`, `ProbabilityTheory.isotropic_kroneckerFixedPoint_closedForm`). Proved under standard Lean axioms.
- `PaperLib/Probability/RandomMatrix/KroneckerCapacity.lean` — Canonical Kronecker log-determinant mutual information functional (`ProbabilityTheory.kroneckerLogDetMI`), integrability, asymptotic schedule predicate (`ProbabilityTheory.IsKroneckerAsymptoticSchedule`), and unconditional standard-Lean-axioms proofs of the deterministic EMI equivalent (`ProbabilityTheory.couillet_debbah_silverstein_kronecker_emi`) and Gaussian CLT (`ProbabilityTheory.hachem_kronecker_mutual_info_clt`) together with normalized mean convergence, standardized outage approximation, and strict non-vacuity/boundary results.

### Paper Modules (`Papers.arxiv_2510_20307`)

- `Papers/arxiv_2510_20307.lean` — Root umbrella importing all seven paper modules.
- `Papers/arxiv_2510_20307/Defs.lean` — Dual-SIM architecture (`SIMArchitecture`), stacked layer phase-shift matrices and products (`txSIMMatrix`, `rxSIMMatrix`, `layerPhaseMatrix`), spatial correlation models (sinc and unit-modulus tori), Rayleigh–Sommerfeld diffraction coefficients, path-loss model, HMIMO channel (`totalChannel`), instantaneous mutual information (`mutualInfo`), Rayleigh fading law (`rayleighChannelLaw`), and asymptotic Assumptions 1–3 (`SatisfiesAssumption1`, `SatisfiesAssumption2`, `SatisfiesAssumption3`).
- `Papers/arxiv_2510_20307/MutualInformation.lean` — Channel scaling bridge (`integral_mutualInfo_rayleighChannelLaw_eq`), deterministic equivalent (`sim_emi_detEquiv_tendsto`, `sim_emi_detEquiv_normalized_tendsto`, Theorem 1), central limit theorem (`sim_mutualInfo_clt`, Theorem 2 and Appendix A), isotropic closed-form cases (`sim_isotropic_detEquiv_eq`, `sim_isotropic_variance_eq`, Propositions 1–2), and joint asymptotic non-vacuity witness (`sim_joint_asymptotic_witness`).
- `Papers/arxiv_2510_20307/OutageOptimization.lean` — Exact outage probability (`outageProb`), asymptotic Gaussian outage approximation (`sim_outageProb_approx_tendsto`, `sim_outageProb_approx_pointwise_sim`, Theorem 3), optimization problem `(P)` over compact feasible phase tori (`feasibleSIMPhases`, global minimizer existence `exists_minimizer_approxOutageObj`), projected gradient algorithm (`projGradAscentStep`, `projGradDescentStep`, Algorithm 1), smooth implicit fixed-point differentiation, and trace Wirtinger chain-rule identities.
- `Papers/arxiv_2510_20307/OutageGradients.lean` — Repaired Fréchet and complex conjugate Wirtinger gradients for the outage objective (`conjWirtingerGrad_approxOutageObj_tx_eq`, `conjWirtingerGrad_approxOutageObj_rx_eq`, Proposition 3 and Appendix B), mean mutual information via the envelope theorem for `kroneckerDetEquiv` (`conjWirtingerGrad_simMeanMI_tx`, `conjWirtingerGrad_simMeanMI_rx`, Lemma 1 and Appendix C), and mutual information variance (`conjWirtingerGrad_simVarMI_tx`, `conjWirtingerGrad_simVarMI_rx`, Lemma 2 and Appendix D), plus joint non-vacuity (`sim_gradients_joint_witness`).
- `Papers/arxiv_2510_20307/FiniteSNRDMT.lean` — Finite-SNR multiplexing gain (`rateOfMultiplexingGain`, Definition 1), implicit SNR calculus for `kroneckerFixedPoint`, `kroneckerGammaR`, `kroneckerGammaT`, `kroneckerDetEquiv`, `kroneckerVariance`, and SNR gain ratio (`snrRatioG`, `snrRatioGDeriv`), repaired finite-SNR DMT (`finiteSNRDiversityGain`, Theorem 4 and Appendix E), isotropic positivity (`finiteSNRDiversityGain_one_one_pos`), and joint dual-SIM non-vacuity (`simFiniteSNRDiversityGain_isotropic_pos`).
- `Papers/arxiv_2510_20307/Counterexamples.lean` — Canonical-carrier counterexamples under standard Lean axioms for Section III (Assumptions 1–3 sufficiency gaps, Theorem 1, Theorem 2, Propositions 1–2) and Section IV (Algorithm 1, Proposition 3).
- `Papers/arxiv_2510_20307/GradientDMTCounterexamples.lean` — Canonical-carrier counterexamples under standard Lean axioms for Section IV-C (Lemma 1 / Appendix C, Lemma 2 / Appendix D) and Section V (Theorem 4 / Appendix E).

## Scope

All definitions and proofs use only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Megatheorem axioms: None.

Every mathematical result across Sections II–V (Sections 2–5) and Appendices A–E of `arXiv:2510.20307v1` is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with non-mathematical sections (Section I introduction, qualitative architectural comparisons in Sections II-C and V-A, Section VI Monte Carlo simulation plots Figs. 2–9, and Section VII conclusion) containing no additional mathematical theorems.
