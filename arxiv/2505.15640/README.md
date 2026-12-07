# Damping Optimization of Discrete Mechanical Systems — Rod/String Model (`arXiv:2505.15640v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ninoslav Truhar and Krešimir Veselić, *"Damping optimization of discrete mechanical systems -- rod/string model"* (`arXiv:2505.15640v1`).

## Formalization Notes

Formalizing Ninoslav Truhar and Krešimir Veselić, *"Damping optimization of discrete mechanical systems -- rod/string model"* (`arXiv:2505.15640v1`, `OptDampPositMC2025.tex`), identified the following mathematical adjustments and domain clarifications relative to the compiled source text. Each point is documented below together with explicit counterexamples where applicable and the exact statements proved in Lean 4.

### 1. Dimension Dependence of the Truncated Trace Coefficient `b` (Section 3.4, Remark 1, lines 1339–1365)

- **Source location**: `arXiv:2505.15640v1`, Section 3.4, Remark 1 (lines 1339–1365).
- **Compiled claim**: Remark 1 states that when the eigenpairs $(\omega_k, u_k)$ are independent of the ambient dimension $n$ and the summation cutoff $s$ is fixed, both quantities $a$ and $b$ in Equations (36) and (37) remain equal for any $n > s$.
- **Mathematical correction**: While $a = \sum_{k=1}^s 2 / c_k^2$ depends only on modes $k \in \{1, \dots, s\}$ and is therefore independent of $n \ge s$, the coefficient $b$ contains coupling sums over all $j \in \{1, \dots, n\} \setminus \{k\}$, which vary strictly with $n$ whenever $c_j \neq 0$ for $j > s$.
- **Lean counterexample & resolution**:
  - Counterexamples on strictly increasing positive spectra $\omega$ and non-vanishing mode couplings $c$: `Papers.arxiv_2505_15640.exists_fin_two_three_veselicCoeffB_lt` (strict increase from $n = 2$ to $n = 3$ for $\omega_k = k$, $c_k = 1$) and `Papers.arxiv_2505_15640.exists_fin_two_three_veselicCoeffB_two_gt` (strict decrease when the high-mode coupling $c_3$ is small relative to $c_1$) in `Papers/arxiv_2505_15640/RankOneLyapunov.lean`.
  - Invariance of $a$ (`partialVeselicCoeffA_eq_of_le`) and exact monotonicity under aligned weights (`partialVeselicCoeffB_lt_succ_of_aligned`, `partialVeselicCoeffB_one_strictMono`) are proved in `Papers/arxiv_2505_15640/RankOneLyapunov.lean`.

### 2. Trigonometric Formula Adjustments for `b₂(n)`, `b₃(n)`, and $\Gamma(j, k, \mathbf{p})$ (Section 3.3, Equations (44)–(47))

- **Source location**: `arXiv:2505.15640v1`, Section 3.3, Equations (45) and (46) and the unnumbered display defining $\Gamma(j, k, \mathbf{p})$ preceding line 1006.
- **Compiled claim**: Equation (45) prints an extra outer sum $\sum_{j \neq k}^n$ outside the squared inner sum in $b_3(n)$. Equation (46) writes the second numerator term of $b_2(n)$ with $2\sin^2\bigl(\frac{\pi k n \mathbf{p}}{n+1}\bigr)$ in place of $\sin^2\bigl(\frac{\pi k n \mathbf{p}}{n+1}\bigr)$, and the unnumbered display defining $\Gamma(j, k, \mathbf{p})$ omits the leading factor of $2$ on $\sin^2\bigl(\frac{\pi k}{2n+2}\bigr)$ while retaining the factor of $2$ inside the parenthetical sum.
- **Mathematical correction**: Expanding Equations (44)–(45) (which substitute $\omega_m^2 = 4\sin^2\bigl(\frac{\pi m}{2n+2}\bigr)$, $c_m^2 = \frac{2}{n+1}\sin^2\bigl(\frac{\pi m n \mathbf{p}}{n+1}\bigr)$, and $(\omega_k^2 - \omega_j^2)^2 = 4\bigl(\cos\frac{\pi j}{n+1} - \cos\frac{\pi k}{n+1}\bigr)^2$ into Equation (37)) gives the exact single-sum formula for $b_3(n)$ (matching Equation (47)) and, after correcting Equation (46) and line 999, the exact $b_2(n)$ summand numerator
  $$2\sin^2\left(\frac{\pi j}{2n+2}\right)\left(\sin^2\left(\frac{\pi j n \mathbf{p}}{n+1}\right) + \sin^2\left(\frac{\pi k n \mathbf{p}}{n+1}\right)\right) + 2\sin^2\left(\frac{\pi k}{2n+2}\right)\left(3\sin^2\left(\frac{\pi j n \mathbf{p}}{n+1}\right) + \sin^2\left(\frac{\pi k n \mathbf{p}}{n+1}\right)\right).$$
- **Lean formalization**: `stringEnergyGamma`, `stringEnergyB2`, `stringEnergyB3`, `veselicEnergyB2_eq_stringEnergyB2`, and `veselicEnergyB3_eq_stringEnergyB3` in `Papers/arxiv_2505_15640/StringChainModel.lean`, together with the exact limiting expression `energyLimitB2` and `tendsto_stringEnergyB2_div_n` in `Papers/arxiv_2505_15640/AsymptoticSlopes.lean`.

### 3. Upper Bound on $\Gamma(j, k, \mathbf{p})$ for High Modes $j + k > n + 1$ (Section 3.3, lines 1006–1012)

- **Source location**: `arXiv:2505.15640v1`, Section 3.3 (unnumbered display equations on lines 1006–1012).
- **Compiled claim**: In the convergence proof for $b_2(n)/n$, the paper applies the Jordan inequality $\sin\theta \ge \frac{2}{\pi}\theta$ to $\sin\bigl(\frac{(j+k)\pi}{2(n+1)}\bigr)$ for all $j \neq k$ up to $n$ to deduce
  $$\Gamma(j, k, \mathbf{p}) \le \frac{4(n+1)(j^2 + 2k^2)}{\pi^2 n (j-k)^2 (j+k)^2}.$$
- **Mathematical correction**: When $j + k > n + 1$, the argument $\theta = \frac{(j+k)\pi}{2(n+1)}$ lies in $(\pi/2, \pi)$, where $\sin\theta \ge \frac{2}{\pi}\theta$ fails. Moreover, because the intermediate estimate omits constant factors from the denominator/numerator, the claimed line 1011 upper bound already fails at $n = 2$, $k = 1$, $j = 2$, $\mathbf{p} = 1/2$, where $\Gamma(2, 1, 1/2) = 5/8 > 4/\pi^2$.
- **Lean counterexample & resolution**:
  - Counterexample: `Papers.arxiv_2505_15640.exists_counterexample_gamma_bound_1011` in `Papers/arxiv_2505_15640/HarmonicTrigBounds.lean`.
  - Uniform lower bound for high modes $j + k > n + 1$ (`abs_cos_sub_cos_ge_of_add_gt` in `Papers/arxiv_2505_15640/HarmonicTrigBounds.lean`) and complete dominated-convergence proof of Equation (54) (`tendsto_stringEnergyB2_div_n`, `tendsto_stringEnergyB_div_n` in `Papers/arxiv_2505_15640/AsymptoticSlopes.lean`).

### 4. Factor-of-Two Constants in Asymptotic `b₁` and Displacement Trace Formulas (Sections 3.3–3.4)

- **Source location**: `arXiv:2505.15640v1`, Section 3.3 (Equation (49), lines 984–987) and Section 3.4 (Equations (60)–(71), lines 1218–1311).
- **Compiled claim**: Equation (49) writes $\lim_{n\to\infty} b_1(n)/n = \sum_{k=1}^s \frac{2\sin^2(\pi k \mathbf{p})}{\pi^2 k^2}$. For the displacement projection $Z_\Delta = \operatorname{diag}(\Omega_s^{-2}, 0_{n-s}) \oplus 0_n$ (Equation (69)), Equation (61) writes $a_K(n) = \sum_{k=1}^s \frac{2}{\omega_k^2 c_k^2}$, Equation (63) writes $\gamma_1(s, \mathbf{p}) = \sum_{k=1}^s \frac{1}{k^2 \pi^2} \csc^2(\pi k \mathbf{p})$, Equation (64) writes $\lim_{n\to\infty} b_{K1}(n)/n^3 = \sum_{k=1}^s \frac{2 \sin^2(\pi k \mathbf{p})}{\pi^4 k^4}$, Equation (67) prints $a(n)/n^3$ for $a_K(n)/n^3$, and Theorem 2 (Equation (71)) writes $\xi(\mathbf{p}, s) = 2\sqrt{\gamma_1(s, \mathbf{p})\gamma_2(s, \mathbf{p})}$.
- **Mathematical correction**: For $b_1(n) = \sum_{k=1}^s \frac{c_k^2}{2\omega_k^2} = \sum_{k=1}^s \frac{\sin^2(\pi k n \mathbf{p}/(n+1))}{4(n+1)\sin^2(\pi k/(2n+2))}$, dividing by $n$ and letting $n \to \infty$ gives $\beta_{11}(s, \mathbf{p}) = \sum_{k=1}^s \frac{\sin^2(\pi k \mathbf{p})}{\pi^2 k^2}$ (without the numerator factor of $2$). Similarly, because the lower-right block of $Z_\Delta$ is $0_n$ rather than $\operatorname{diag}(\Omega_s^{-2}, 0_{n-s})$, only the upper-left block $X_{11}$ contributes to $\operatorname{tr}(Z_\Delta X)$. Consequently, the true coefficient is
  $$a_K^{\mathrm{true}}(n) = \sum_{k=1}^s \frac{1}{\omega_k^2 c_k^2} = \frac{1}{2} a_K(n),$$
  giving $\gamma_1^{\mathrm{true}}(s, \mathbf{p}) = \frac{1}{2}\gamma_1(s, \mathbf{p}) = \sum_{k=1}^s \frac{1}{2 k^2 \pi^2 \sin^2(\pi k \mathbf{p})}$ and $\xi^{\mathrm{true}}(\mathbf{p}, s) = \frac{1}{\sqrt{2}}\xi(\mathbf{p}, s)$, while the exact limit of $b_{K1}(n)/n^3$ is $\sum_{k=1}^s \frac{\sin^2(\pi k \mathbf{p})}{\pi^4 k^4}$ (without the factor of $2$ in Equation (64)).
- **Lean formalization**:
  - The exact limits (`energyLimitB1`, `dispLimitB1`, `tendsto_stringEnergyB1_div_n`, `tendsto_stringDispB1_div_n_cube`), both the exact and printed displacement quantities (`stringDispATrue` vs. `stringDispAPaper`, `dispLimitATrue` vs. `dispLimitAPaper`, `optimalDispTraceTrue` vs. `optimalDispTracePaper`, `dispOptimalTraceSlopeTrue` vs. `dispOptimalTraceSlopePaper`), their exact scaling identities (`stringDispAPaper_eq_two_mul_stringDispATrue`, `dispLimitAPaper_eq_two_mul_dispLimitATrue`, `optimalDispTracePaper_eq_sqrt_two_mul_true`, `dispOptimalTraceSlopePaper_eq_sqrt_two_mul_true`), and Theorem 2 limits (`tendsto_optimalDispTraceTrue_div_n_cube`, `tendsto_optimalDispTracePaper_div_n_cube`) are proved in `Papers/arxiv_2505_15640/StringChainModel.lean`, `Papers/arxiv_2505_15640/AsymptoticSlopes.lean`, and `Papers/arxiv_2505_15640/MainTheorems.lean`.

### 5. Implicit Non-Nodal Conditions in Finite-`n` and Asymptotic Theorems (Sections 3.1–3.4, Theorems 1–2)

- **Source location**: `arXiv:2505.15640v1`, Section 3.1 (Equation (32)), Section 3.2 (lines 843–844 after Equation (34)), and Sections 3.3–3.4 (Theorems 1 and 2, Equations (48)–(71)).
- **Compiled convention & adjustment**: While Section 3.2 explicitly requires non-vanishing modal couplings $c_i \neq 0$ for the Lyapunov trace formulas (Equations (35)–(37)), the asymptotic statements in Sections 3.3–3.4 are written for arbitrary continuous positions $\mathbf{p} \in (0, 1)$. For finite $n$, Hurwitz stability and the minimal-trace formulas hold whenever every discrete mode coupling is non-vanishing (`∀ j : Fin n, stringModeVec n p j ≠ 0`). Uniform all-$n$ non-vanishing holds both for irrational positions (`Irrational p`) and for unit-fraction positions $\mathbf{p} = 1/q$ ($q \ge 2$), whereas non-unit rational positions in $(0, 1)$ can hit discrete nodes along subsequences of $n$ (for example, $c_2(2/3, 3) = 0$). Moreover, in the $n \to \infty$ limit, any rational position $\mathbf{p} = r/q \in \mathbb{Q} \cap (0, 1)$ with denominator $q \le s$ hits a continuous node $\sin(\pi q \mathbf{p}) = 0$, causing $\alpha_1(s, \mathbf{p})$, $\gamma_1^{\mathrm{true}}(s, \mathbf{p})$, and the normalized optimal traces to diverge to $+\infty$ (for instance, at $\mathbf{p} = 1/2 \in (0, 1)$ and $s = 2$).
- **Lean formalization**:
  - Finite-$n$ Hurwitz stability and trace minimization (`isHurwitzStable_stringPhaseSpaceMatrix`, `isLeast_primalEnergyTrace`, `isLeast_primalDispTrace`, and Section 4 band-cut minimizations in `ModalReduction.lean` and `MainTheorems.lean`) assume only the sharp finite-$n$ non-nodal condition `∀ j : Fin n, stringModeVec n p j ≠ 0`, with all-$n$ corollaries for both irrational positions (`*_of_irrational`) and unit fractions $\mathbf{p} = 1/q$ with $q \ge 2$ (`stringModeVec_ne_zero_of_unitFraction`, `isHurwitzStable_stringPhaseSpaceMatrix_of_unitFraction`, `isLeast_primalEnergyTrace_of_unitFraction`, `isLeast_primalDispTrace_of_unitFraction`), plus the rational nodal witness `stringModeVec_two_three_one_eq_zero` at $\mathbf{p} = 2/3, n = 3$.
  - The $n \to \infty$ limit theorems (`tendsto_stringEnergyA_div_n`, `tendsto_stringEnergyB3_div_n`, `tendsto_stringEnergyB_div_n`, `tendsto_stringDispATrue_div_n_cube`, `tendsto_stringDispAPaper_div_n_cube`, `tendsto_stringDispB3_div_n_cube`, `tendsto_stringDispB_div_n_cube`, `tendsto_optimalEnergyTrace_div_n`, `tendsto_optimalDispTraceTrue_div_n_cube`, `tendsto_optimalDispTracePaper_div_n_cube`) assume the sharp non-nodal condition `∀ k ∈ Finset.Icc 1 s, Real.sin (Real.pi * (k : ℝ) * p) ≠ 0` (covering all `Irrational p`, all unit fractions $1/q$ with $q > s$, and all non-resonant rationals such as $\mathbf{p} = 0.495$ at $s = 100$), with specialized `*_of_irrational` and `*_of_unitFraction` corollaries, while `tendsto_optimalEnergyTrace_two_half_atTop` and `tendsto_optimalDispTraceTrue_two_half_atTop` prove divergence to $+\infty$ at $\mathbf{p} = 1/2 \in (0, 1)$ when $s = 2$.

## Source & Attribution

- **Title**: Damping optimization of discrete mechanical systems -- rod/string model
- **Authors**: Ninoslav Truhar, Krešimir Veselić
- **Copyright**: Copyright © 2025 Ninoslav Truhar and Krešimir Veselić.
- **Source**: [https://arxiv.org/abs/2505.15640](https://arxiv.org/abs/2505.15640) (`arXiv:2505.15640v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: This material is provided as-is without warranties or representations of any kind (see CC BY 4.0 Section 5, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: Adapted work — mathematical definitions, theorem statements, and proofs have been translated and formalized into Lean 4 (AI-generated formalization).
- **Non-Endorsement**: No endorsement by the original authors or licensors is implied.

## Overview & Module Map

The formalization comprises seven modules under `Papers/arxiv_2505_15640/` inside `namespace Papers.arxiv_2505_15640`:

1. **`Papers/arxiv_2505_15640/PhaseSpaceCriteria.lean`** (`Section 2`):
   - Second-order to first-order modal phase-space transformation (`phaseSpaceMatrix`, `phaseSpaceTransform`, `hasDerivAt_phaseSpaceTransform`).
   - Primal-dual Lyapunov trace duality (`trace_mul_lyapunov_duality`, `trace_dual_lyapunov_eq`, `trace_infiniteControllabilityGramian_eq`).
   - Total average displacement Lyapunov equation and positive definiteness (`displacementGramian`, `lyapunov_displacementGramian`, `posDef_displacementGramian`, `posDef_of_lyapunov_disp`), phase-space reflection involution `J` (`phaseSpaceJ_conj_phaseSpaceMatrix`, `trace_displacement_eq_trace_mul_primal`), and `1`-DOF optimal viscosity formulas (`oscillatorLyap1D`, `trace_oscillatorLyap1D_energy_min_iff`, `trace_oscillatorLyap1D_displacement_min_iff`).
2. **`Papers/arxiv_2505_15640/RankOneLyapunov.lean`** (`Section 3`):
   - Closed-form symmetric solution `rankOneLyapSol` to `Aᵀ X + X A = -I` for rank-one modal damping (`rankOneLyapSol_lyapunov`, `eq_rankOneLyapSol_of_lyapunov`) and Hurwitz stability (`isHurwitzStable_rankOneDampedMatrix`).
   - Closed-form Veselić trace coefficients `veselicCoeffA`, `veselicCoeffB`, `veselicTopCoeffA`, `veselicTopCoeffB`, optimal viscosity characterization `v = √(a / b)` (`div_add_mul_eq_two_mul_sqrt_iff`), and minimal trace `2 * √(a * b)` (`isLeast_trace_diag_mul_rankOneLyapSol`, `isLeast_trace_topDiag_mul_rankOneLyapSol`).
   - Dimension-dependence analysis for Remark 1 (`exists_fin_two_three_veselicCoeffB_lt`, `exists_fin_two_three_veselicCoeffB_two_gt`).
3. **`Papers/arxiv_2505_15640/StringChainModel.lean`** (`Section 3.1`–`3.4`):
   - Discrete uniform mass-spring-damper chain eigenpairs via `Matrix.poissonTridiag` and `Matrix.dstOneMatrix` (`stringEigenfreq`, `stringModeVec`, `dstOneMatrix_conj_poissonTridiag`, `dstOneMatrix_conj_single_eq_stringModeVec`).
   - Continuous string/rod eigenmodes (`contStringMode_ode`, `contRodMode_ode`) and non-vanishing at irrational and unit-fraction damper positions (`stringModeVec_ne_zero_of_irrational`, `stringModeVec_ne_zero_of_unitFraction`, `contStringDampingVec_ne_zero_of_irrational`), plus the nodal witness `stringModeVec_two_three_one_eq_zero`.
   - Exact finite-`n` coefficients `stringEnergyA`, `stringEnergyB`, `stringDispATrue`, `stringDispAPaper`, and `stringDispB`.
4. **`Papers/arxiv_2505_15640/ModalReduction.lean`** (`Section 3.1`, `3.3`, `3.4`, `4`):
   - Spatial-to-modal ODE reduction of the mass-spring chain (`hasDerivAt_stringPhaseSpaceTransform`) and Hurwitz stability under non-nodal, irrational, and unit-fraction positions (`isHurwitzStable_stringPhaseSpaceMatrix`, `isHurwitzStable_stringPhaseSpaceMatrix_of_irrational`, `isHurwitzStable_stringPhaseSpaceMatrix_of_unitFraction`).
   - Primal Lyapunov solutions (`rankOnePrimalLyapSol`), spectral band-cut projections (`energyBandCutProjection`, `displacementBandCutProjection`), and finite-`n` minimal trace theorems (`isLeast_trace_stringEnergyPrimalLyapSol`, `isLeast_trace_stringDisplacementPrimalLyapSol`).
5. **`Papers/arxiv_2505_15640/HarmonicTrigBounds.lean`** (`Section 3.3`):
   - Partial-fraction telescoping identities and generalized harmonic number limits (`sum_inv_sq_sub_sq_Icc`, `tsum_inv_sq_sub_sq_Ioi`).
   - Uniform Jordan-inequality denominator bounds for both `j + k ≤ n + 1` and `j + k > n + 1` (`abs_cos_sub_cos_ge_of_add_le`, `abs_cos_sub_cos_ge_of_add_gt`), counterexample `exists_counterexample_gamma_bound_1011` to the intermediate bound on `Γ(j, k, p)`, and uniform non-nodal lower positivity under `Irrational p` (`sin_pi_mul_pos_ne_zero_of_irrational`, `exists_pos_le_sin_sq_of_irrational`).
6. **`Papers/arxiv_2505_15640/AsymptoticSlopes.lean`** (`Section 3.3`–`3.4`):
   - Dominated-convergence `n → ∞` limits for `a(n)/n`, `b(n)/n`, `a_K(n)/n³`, and `b_K(n)/n³` under the sharp non-nodal condition `∀ k ∈ {1, …, s}, sin(π k p) ≠ 0` (`tendsto_stringEnergyA_div_n`, `tendsto_stringEnergyB_div_n`, `tendsto_stringDispATrue_div_n_cube`, `tendsto_stringDispB_div_n_cube`).
7. **`Papers/arxiv_2505_15640/MainTheorems.lean`** (`Section 3.3`, `3.4`, `4`):
   - **Theorem 1** (Section 3.3, Equation (58)): `isLeast_primalEnergyTrace`, `isLeast_primalEnergyTrace_of_irrational`, `isLeast_primalEnergyTrace_of_unitFraction`, `tendsto_optimalEnergyTrace_div_n` (with `*_of_irrational`, `*_of_unitFraction`, and divergence witness `tendsto_optimalEnergyTrace_two_half_atTop`).
   - **Theorem 2** (Section 3.4, Equation (71)): `isLeast_primalDispTrace`, `isLeast_primalDispTrace_of_irrational`, `isLeast_primalDispTrace_of_unitFraction`, `tendsto_optimalDispTraceTrue_div_n_cube`, `tendsto_optimalDispTracePaper_div_n_cube` (with `*_of_irrational`, `*_of_unitFraction`, and divergence witness `tendsto_optimalDispTraceTrue_two_half_atTop`).
   - **Section 4 Band-Cut Minimization & Symmetry**: `isLeast_trace_stringEnergyBandCutPrimalLyapSol`, `isLeast_trace_stringDisplacementBandCutPrimalLyapSol`, and `p ↔ 1 - p` spatial reflection invariance (`energyOptimalTraceSlope_one_sub`, `dispOptimalTraceSlopeTrue_one_sub`).

## Scope

- Every formal mathematical definition, lemma, proposition, and theorem in `arXiv:2505.15640v1` is formalized and proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical optimization tables and plots in Section 4 (`Tables 1–6`) are computational illustrations rather than formal theorem statements; the exact band-cut trace minimization formulas (`Z_{(i₀, s)}`) and `p ↔ 1 - p` reflection symmetries underlying those examples are proved in `ModalReduction.lean` and `MainTheorems.lean`. See [Formalization Notes](#formalization-notes) for mathematical adjustments and domain clarifications relative to the source text.
