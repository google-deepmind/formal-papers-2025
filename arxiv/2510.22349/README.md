# Traveling Waves in Nonclassical Diffusion Equations (`arXiv:2510.22349v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William Barker, Le Xuan Dong, Vu Trong Luong, and Nguyen Duong Toan,
*"Traveling waves in nonclassical diffusion equations"* (`arXiv:2510.22349v1`, submitted
2025-10-25).

## Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, and corollaries of the compiled
source (`Traveling_waves_in_nonclassical_diffusion_equations.tex`, `arXiv:2510.22349v1`) are
formalized inside `namespace Papers.arxiv_2510_22349` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Seven statement discrepancies identified between the compiled preprint and the mathematical
hypotheses needed in the proofs are documented in
[Formalization Notes](#formalization-notes) alongside compiling counterexamples on the
paper's function spaces and sharp repaired theorems.

## Module Map

- [`Preliminaries.lean`](Papers/arxiv_2510_22349/Preliminaries.lean) (Section 2, Theorem 2.5) —
  pointwise partial orders (`StrictPointwiseLt`, `monotone_iff_map_nonneg`), bounded continuous
  derivative spaces `BC^k(ℝ, ℝ)` (`MemBCk`, `BCk`), whole-line Sobolev spaces `W^{1,p}(ℝ)`,
  `W^{2,∞}(ℝ)`, `W^{3,∞}(ℝ)` (`SobolevW1p`, `SobolevW2Infty`, `SobolevW3Infty`), Morrey/Sobolev
  embeddings (`sobolevW1p_embedding_linfty`, `sobolevW2InftyEquiv`, `sobolevW3InftyEquiv`,
  `memBCk_three_iff_memW3InftyReal`), and Rouché's theorem (`rouche_theorem`).
- [`GreensKernel.lean`](Papers/arxiv_2510_22349/GreensKernel.lean) (Section 3, Lemma 3.1,
  Proposition 3.2, Proposition 3.3, Lemma 3.6) — traveling-wave PDE and profile ODE
  (`nonclassicalWavePDE`, `profileODE`, `diffOp`, `Gamma`, `H_op`), structural conditions
  `(C1)`–`(C3)` (`CondC1`, `CondC2`, `CondC3`, `condC3_of_condC1_condC2`), monotonicity and bounds
  of `H` (`lemma_3_1_bounds`, `lemma_3_1_monotone`, `lemma_3_1_order_preserving`), characteristic
  cubic root localization (`charPoly_imag_ne_zero`, `charPoly_rootCount`), and the Green kernel
  `G` with its `C^1` regularity, second-derivative jump, negativity, exponential decay, and
  unit-mass integral (`greenKernel`, `greenKernel_continuous`, `greenKernel_deriv_continuous`,
  `greenKernel_secondDeriv_jump`, `greenKernel_neg`, `greenKernel_exp_decay`,
  `integral_greenKernel`).
- [`LinearOperator.lean`](Papers/arxiv_2510_22349/LinearOperator.lean) (Section 3) — exponentially
  weighted spaces `B_μ(ℝ, ℝ)` and `BC^3_μ(ℝ, ℝ)` (`B_mu`, `MemBC3_mu`, `BC3_mu`), invertibility of
  `L : BC^3_μ(ℝ, ℝ) → B_μ(ℝ, ℝ)` (`diffOp_bijective_weighted`), and representation of `-L⁻¹` as
  convolution against `-G` (`diffOpInvWeighted_bounded`, `diffOpInvWeighted_eq_greenConvolution`).
- [`UpperLowerSolutions.lean`](Papers/arxiv_2510_22349/UpperLowerSolutions.lean) (Section 3,
  Definition 3.4, Lemma 3.5) — smooth upper and lower solutions (`IsUpperSolution`,
  `IsLowerSolution`), the integral operator `F` (`F_op`), order inequalities
  (`upperSolution_imp_F_le`, `lowerSolution_imp_le_F`), and equivalence of fixed points of `F` with
  traveling-wave solutions (`F_op_eq_self_iff_profileODE`).
- [`MonotoneIteration.lean`](Papers/arxiv_2510_22349/MonotoneIteration.lean) (Section 3.1,
  Lemma 3.7, Lemma 3.8, Theorem 3.9, Lemma 3.10, Theorem 3.11) — order interval `Γ_0` in
  `B_μ(ℝ, ℝ)` (`GammaOrderInterval`), continuity and compactness of `F` in `B_μ`
  (`F_weighted_continuous`, `F_weighted_isCompact_closure_image`), Schauder fixed-point existence
  of monotone traveling waves between upper and lower solutions
  (`exists_travelingWave_between_upper_lower`), derivative vanishing at `±∞`
  (`tendsto_deriv_zero_of_uniformContinuous_of_tendsto`), and asymptotic boundary limit
  identification when `lim_{ξ → +∞} \underline{ϕ}(ξ) > 0`
  (`exists_travelingWave_of_lowerSolution_limit_pos`).
- [`PiecewiseSolutions.lean`](Papers/arxiv_2510_22349/PiecewiseSolutions.lean) (Section 3.1,
  Definitions 3.12–3.13, Lemma 3.14) — piecewise-`C^2`/`C^3` supersolutions/subsolutions
  (`IsSupersolution`, `IsSubsolution`), `BC^1` quasi upper/lower solutions
  (`IsQuasiUpperSolution`, `IsQuasiLowerSolution`), piecewise integration by parts against `G`
  (`piecewise_green_ibp`, `phi_sub_F_op_piecewise_eq`), and order preservation
  `F(\overline{ϕ}) ≤ \overline{ϕ}` / `\underline{ϕ} ≤ F(\underline{ϕ})`
  (`quasiUpperSolution_imp_F_le`, `quasiLowerSolution_imp_le_F`).
- [`PiecewiseBootstrap.lean`](Papers/arxiv_2510_22349/PiecewiseBootstrap.lean) (Section 3.1,
  Theorem 3.15, Corollary 3.16, Lemmas 3.17–3.18) — Sobolev regularity bootstrapping
  `F(Γ) ⊆ W^{2,∞}(ℝ)`, `F²(Γ) ⊆ W^{3,∞}(ℝ)`, `F³(Γ) ⊆ BC^3(ℝ)` (`F_op_mem_w2Infty`,
  `F_op_iter`, `F_op_iter_zero`, `F_op_iter_succ`, `F_op_iter2_w3Infty`,
  `F_op_iter3_memBCk_three`), upgrading `F³(\overline{ϕ})` and `F³(\underline{ϕ})` to `C^3`
  upper/lower solutions (`isUpperSolution_F_op_iter3`, `isLowerSolution_F_op_iter3`), and existence
  of traveling waves between quasi upper and lower solutions
  (`exists_travelingWave_between_quasi_upper_lower`,
  `exists_travelingWave_of_quasiLowerSolution_limit_pos`).
- [`DelayedCharacteristic.lean`](Papers/arxiv_2510_22349/DelayedCharacteristic.lean) (Section 4,
  Lemmas 4.1–4.3) — non-delayed characteristic cubic `\Delta_0(\lambda)` (`charPolyZeroReal`,
  `charPolyZero_has_neg_at_min_iff`, `charPolyZero_exists_two_pos_roots_iff`,
  `charPolyZero_root_structure`), delayed characteristic function `\Delta(\lambda, r)`
  (`charDelayReal`, `charDelay`), persistence of two positive real roots
  `0 < \eta_1(r) < \eta_2(r)` for small delay `r ∈ [0, r_0]` (`charDelay_root_persistence`), and
  strict negativity of `\Delta(\lambda, r)` on `(\eta_1(r), \eta_2(r))`
  (`charDelay_neg_between_roots`).
- [`Applications.lean`](Papers/arxiv_2510_22349/Applications.lean) (Section 4, Lemmas 4.4–4.6,
  Corollary 4.7) — delayed logistic nonclassical diffusion equation (`delayedLogisticReaction`,
  `delayedLogisticProfileODE`), quasi-monotonicity and clamped structural conditions
  (`delayedLogisticReaction_quasimonotone`, `delayedLogisticClamped_condC1`–`_condC3`), explicit
  piecewise exponential quasi upper and lower solutions (`delayedLogisticUpper`,
  `delayedLogisticLower`, `delayedLogisticUpper_isQuasiUpperSolution`,
  `delayedLogisticLower_properties`), existence of monotone traveling waves connecting `0` to `1`
  for small delays (`delayedLogistic_exists_travelingWave`), and an explicit parameter instantiation
  at `(c, D) = (4, 1)` (`delayedLogistic_exists_travelingWave_c4_D1`).
- [`Errata/GreenCounterexample.lean`](Papers/arxiv_2510_22349/Errata/GreenCounterexample.lean),
  [`Errata/PiecewiseJump.lean`](Papers/arxiv_2510_22349/Errata/PiecewiseJump.lean), and
  [`Errata.lean`](Papers/arxiv_2510_22349/Errata.lean) — formalized counterexamples for all seven
  compiled statement discrepancies recorded in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Traveling waves in nonclassical diffusion equations*
- **Authors / Creators**: William Barker, Le Xuan Dong, Vu Trong Luong, Nguyen Duong Toan
- **Copyright**: Copyright © 2025 the author(s)
- **Source**: `arXiv:2510.22349` (`arXiv:2510.22349v1`, submitted 2025-10-25, `math.AP`),
  https://arxiv.org/abs/2510.22349
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: The original work and this adapted formalization are provided "as-is"
  without warranties or representations of any kind (see CC BY 4.0 §5).
- **Modification & Non-Endorsement Notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the original LaTeX preprint; no
  endorsement by the original authors or arXiv is implied.

## Formalization Notes

This document records mathematical statement discrepancies identified between the compiled LaTeX
source (`Traveling_waves_in_nonclassical_diffusion_equations.tex`, `arXiv:2510.22349`) of
William Barker, Le Xuan Dong, Vu Trong Luong, and Nguyen Duong Toan, *"Traveling waves in
nonclassical diffusion equations"*, and the verified Lean 4 formalization. Each note below is
accompanied by a compiling counterexample on the paper's actual function spaces and operators
together with the sharpened hypothesis under which the corresponding result holds.

### 1. Quasi-Monotonicity Order in `(C2)` and `(C1)` Hypothesis in Lemma 3.1

- **Source location**: Section 3, Lemma 3.1 (lines 593–600) and condition `(C2)` / Eq. `(3.5)`
  (lines 620–624).
- **Discrepancy**:
  1. Condition `(C2)` / Eq. `(3.5)` prints the order hypothesis $0 \le \phi(s) \le \psi(s) \le K$
     in $f_c(\phi) - f_c(\psi) + \beta(\phi(0) - \psi(0)) \ge 0$, which makes $H(\phi)(\xi) =
     \beta\phi(\xi) + f_c(\phi_\xi)$ antitone rather than monotone and is incompatible with `(C1)`
     whenever $\beta > 0$ (take $\phi \equiv 0$ and $\psi \equiv K/2$). Later sections
     (lines 1642 and 1831–1837) apply the monotone order $0 \le \psi(s) \le \phi(s) \le K$.
  2. Lemma 3.1 states only "Assume that `(3.5)`" without explicitly listing `(C1)`
     ($f(\hat{0}) = f(\hat{K}) = 0$), which is needed to bound $H(\phi)(\xi) \le \beta K$ on
     $\Gamma$.
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2510_22349.erratum_condC2_compiled_order_contradicts_condC1`
    (`Papers/arxiv_2510_22349/Errata.lean`): proves `False` from `CondC1` together with the
    literal printed order `CondC2CompiledOrder` for any `c > 0`, `β > 0`, `τ ≥ 0`.
  - `Papers.arxiv_2510_22349.erratum_lemma_3_1_without_condC1`
    (`Papers/arxiv_2510_22349/Errata.lean`): exhibits `f ≡ 1`, `K = β = 1`, and a profile
    `ϕ ∈ Gamma 1` satisfying `(C2)` with `H(ϕ)(0) > β K`.
  - `Papers.arxiv_2510_22349.lemma_3_1_bounds`, `lemma_3_1_monotone`, and
    `lemma_3_1_order_preserving` (`Papers/arxiv_2510_22349/GreensKernel.lean`) prove the full
    conclusions under `(C1)` and the monotone order `CondC2`.

### 2. Sign of $-G$ and Differential-Inequality Converse in Lemma 3.5

- **Source location**: Section 3, Lemma 3.5 (lines 768–793).
- **Discrepancy**:
  1. The lemma omits the hypothesis that the Green kernel satisfies $G(\xi) \le 0$ on $\mathbb{R}$
     (guaranteed when $\Delta(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda - \beta$ has three
     distinct real roots $\lambda_1 < \lambda_2 < 0 < \lambda_3$, Lemma 3.6). When the two
     left-half-plane roots are complex conjugates, $G$ oscillates in sign and $-\mathcal{L}^{-1}$
     is not order-preserving.
  2. Even when $\lambda_1 < \lambda_2 < 0 < \lambda_3$ so $-G > 0$, the reverse implication
     ($F(\phi) \le \phi \implies \mathcal{L}\phi + H(\phi) \le 0$) does not hold in general,
     because $-\mathcal{L}^{-1}$ integrates against a strictly positive smooth kernel and can
     average out a localized positive bump in $\mathcal{L}\phi + H(\phi)$.
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2510_22349.erratum_upperSolution_without_green_sign`
    (`Papers/arxiv_2510_22349/Errata/GreenCounterexample.lean`): for `(c, D, β) = (2, 1, 6)`
    (whose characteristic polynomial has roots `3/2` and `-1 ± I`), constructs a `(C1)`–`(C3)`
    reaction `f` and an upper solution `ϕ ∈ BC^3(ℝ, [0, 1])` with `ϕ(0) < F(ϕ)(0)`.
  - `Papers.arxiv_2510_22349.erratum_upperSolution_converse_fails` and
    `erratum_lowerSolution_converse_fails` (`Papers/arxiv_2510_22349/Errata.lean`): exhibit
    `(C1)`–`(C3)` reactions with three distinct real roots $\lambda_1 < \lambda_2 < 0 < \lambda_3$
    and `ϕ ∈ BC^3(ℝ, [0, K])` satisfying `F(ϕ) ≤ ϕ` (resp. `ϕ ≤ F(ϕ)`) while failing the
    pointwise differential inequality.
  - `Papers.arxiv_2510_22349.upperSolution_imp_F_le`, `lowerSolution_imp_le_F`, and
    `F_op_eq_self_iff_profileODE` (`Papers/arxiv_2510_22349/UpperLowerSolutions.lean`) prove the
    forward order implications and the fixed-point equivalence $F(\phi) = \phi \iff
    \mathcal{L}\phi + H(\phi) = 0$ under three distinct real roots $\lambda_1 < \lambda_2 < 0 < \lambda_3$.

### 3. Non-Closedness of $\Gamma$ in the Weighted Space $B_\mu(\mathbb{R}, \mathbb{R})$ for $\mu > 0$

- **Source location**: Section 3.1, Lemma 3.7(2) (lines 993–1001).
- **Discrepancy**: For $\mu > 0$, the monotone profile class $\Gamma = \{\phi \in BC_{[0,K]}(\mathbb{R}) :
  \phi \text{ nondecreasing}, \lim_{-\infty}\phi = 0, \lim_{+\infty}\phi = K\}$ is not closed
  in $(B_\mu(\mathbb{R}, \mathbb{R}), \|\cdot\|_\mu)$: translating a profile to $+\infty$
  converges to the zero function in the exponentially weighted norm $\|\cdot\|_\mu$, whereas
  $0 \notin \Gamma$. What is closed, convex, bounded, and nonempty in $B_\mu$ is the order interval
  $\Gamma_0 = \{\phi \in B_\mu : \phi \text{ nondecreasing and } \underline{\phi} \le \phi \le \overline{\phi}\}$
  used in Theorem 3.9 (line 1213).
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2510_22349.erratum_gamma_not_closed_in_weighted_space`
    (`Papers/arxiv_2510_22349/Errata.lean`): proves for every $\mu > 0$ and $K > 0$ that the
    translated ramps $\phi_n(\xi) = \max(0, \min(K, K(\xi - n)))$ lie in $\Gamma$ and converge to
    $0$ in $B_\mu(\mathbb{R}, \mathbb{R})$, while $0 \notin \Gamma$.
  - `Papers.arxiv_2510_22349.gammaOrderInterval_isClosed`, `gammaOrderInterval_convex`,
    `gammaOrderInterval_nonempty`, and `gammaOrderInterval_isBounded`
    (`Papers/arxiv_2510_22349/MonotoneIteration.lean`) establish the required closedness and
    convexity on $\Gamma_0$.

### 4. Piecewise Integration-by-Parts Jump Sign, Cornered Supersolutions, and $\phi''$ Jump Sign

- **Source location**: Section 3.1, Lemma 3.14 (lines 1444–1546) and Theorem 3.15–Lemma 3.18
  (lines 1550–1707).
- **Discrepancy**:
  1. In Lemma 3.14, differentiating $G(t - s)$ with respect to $s$ yields
     $\frac{d}{ds}[G(t - s)] = -G'(t - s)$, so integrating $\int_{-\infty}^\infty G(t-s)
     (\mathcal{L}\phi)(s)\,ds$ by parts produces $+\phi(t)$ plus boundary jump terms
     $(c G'(t - t_i) + D G(t - t_i))(\phi'(t_i^-) - \phi'(t_i^+)) + c G(t - t_i)(\phi''(t_i^-) - \phi''(t_i^+))$
     (rather than $-\phi(t)$ with $-D G(t - t_i)$ and no $\phi''$ jump term).
  2. For a cornered supersolution whose derivative jumps downward ($\phi'(t_i^-) - \phi'(t_i^+) > 0$)
     without $C^1$ continuity, the $c G'(t - t_i)$ term changes sign across $t = t_i$ and can
     exceed $-D G(t - t_i)$, so $F(\overline{\phi}) \le \overline{\phi}$ can fail. Even for a
     monotone $BC^1$ quasi upper/lower solution in $\Gamma$ (where $\phi'(t_i^-) = \phi'(t_i^+)$),
     the $c G(t - t_i)(\phi''(t_i^-) - \phi''(t_i^+))$ term can violate
     $F(\overline{\phi}) \le \overline{\phi}$ or $\underline{\phi} \le F(\underline{\phi})$ unless
     the second-derivative jump has the compatible sign ($\phi''(t_i^+) \le \phi''(t_i^-)$ for quasi
     upper solutions and $\phi''(t_i^-) \le \phi''(t_i^+)$ for quasi lower solutions, as holds for
     the explicit Section 4 constructions).
- **Formalized counterexamples & repair**:
  - `Papers.arxiv_2510_22349.erratum_piecewise_jump_sign` and
    `erratum_cornered_supersolution_exceeds_F` (`Papers/arxiv_2510_22349/Errata/PiecewiseJump.lean`):
    verify the exact jump formula at `(c, D, β) = (10, 17, 8)` and construct a piecewise-$C^3$
    $BC(\mathbb{R}, [0, K])$ supersolution with continuous $\phi''$ and $\phi'(0^+) < \phi'(0^-)$
    at `(c, D, β) = (130, 29, 56)`, $K = 1/20$ satisfying $\overline{\phi}(7/2) < F(\overline{\phi})(7/2)$.
  - `Papers.arxiv_2510_22349.erratum_quasiLower_without_dd_jump_violates_F`
    (`Papers/arxiv_2510_22349/Errata.lean`): for `(c, D, β) = (2, 1, 1)` (roots `-1 < -1/2 < 0 < 1`),
    `τ = 0`, `K = 1`, and the clamped logistic reaction, constructs a monotone $BC^1$ quasi lower
    solution (and subsolution) $\underline{\phi} \in \Gamma$ with $\underline{\phi}''(0^+) < \underline{\phi}''(0^-)$
    satisfying $F(\underline{\phi})(0) < \underline{\phi}(0)$.
  - `Papers.arxiv_2510_22349.piecewise_green_ibp`, `phi_sub_F_op_piecewise_eq`,
    `quasiUpperSolution_imp_F_le`, and `quasiLowerSolution_imp_le_F`
    (`Papers/arxiv_2510_22349/PiecewiseSolutions.lean`) prove the exact identity and the resulting
    inequalities for quasi upper and lower solutions with compatible $\phi''$ jump signs.

### 5. Non-Delayed Characteristic Roots

- **Source location**: Section 4, Lemma 4.1 (lines 1782–1791).
- **Discrepancy**: For $\Delta_0(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + 1$ with $c, D > 0$,
  the coefficients have sign pattern $(+, +, -, +)$, so two distinct positive real roots exist if
  and only if $\Delta_0$ takes a negative value at some $\lambda_* > 0$, equivalently at its
  positive critical point $\lambda_{\min} = (-D + \sqrt{D^2 + 3c^2})/(3c)$ (for instance, for
  $(c, D) = (1, 1)$ one has $\Delta_0(\lambda) \ge 22/27 > 0$ for all $\lambda \ge 0$, whereas
  $(c, D) = (4, 1)$ has $\Delta_0(1/2) = -1/4 < 0$).
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2510_22349.erratum_nondelay_root_counterexample`
    (`Papers/arxiv_2510_22349/Errata.lean`): proves that for $(c, D) = (1, 1)$,
    $\Delta_0(\lambda) \ge 22/27 > 0$ for all $\lambda \ge 0$.
  - `Papers.arxiv_2510_22349.charPolyZero_has_neg_at_min_iff`,
    `charPolyZero_exists_two_pos_roots_iff`, and `charPolyZero_root_structure`
    (`Papers/arxiv_2510_22349/DelayedCharacteristic.lean`) characterize the exact two-positive-root
    regime and verify it on $(c, D) = (4, 1)$ (`charPolyZero_witness_c4_D1`).

### 6. Multiple Negative Roots of $\Delta_r(\lambda)$ for Positive Delay $r > 0$

- **Source location**: Section 4, Lemma 4.2 (lines 1810–1813).
- **Discrepancy**: For any fixed $r > 0$, the exponential term $e^{-\lambda r}$ grows faster than
  $|c\lambda^3|$ as $\lambda \to -\infty$, so $\Delta_r(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + e^{-\lambda r}$
  always possesses a second negative real root diverging to $-\infty$ as $r \to 0^+$ in addition
  to the root converging to $\lambda_{\mathrm{neg}} < 0$. On $[0, \infty)$, strict convexity
  ($\Delta_r''(\eta) = 6c\eta + 2D + r^2 e^{-\eta r} > 0$) guarantees uniqueness of the two
  positive roots $0 < \eta_1(r) < \eta_2(r)$.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2510_22349.erratum_delay_multiple_negative_roots`
    (`Papers/arxiv_2510_22349/Errata.lean`): proves that for $(c, D, r) = (4, 1, 1/100)$,
    $\Delta_r$ has at least two distinct negative real roots $\lambda_1 < \lambda_2 < 0$.
  - `Papers.arxiv_2510_22349.charDelay_root_persistence`
    (`Papers/arxiv_2510_22349/DelayedCharacteristic.lean`) establishes uniqueness of the two
    positive roots on $[0, \infty)$ for all $r \ge 0$ and convergence of all three persistent roots
    $(\eta_{\mathrm{neg}}(r), \eta_1(r), \eta_2(r))$ as $r \to 0^+$.

### 7. Global Lipschitz Hypothesis in `(C2)` for the Delayed Logistic Reaction

- **Source location**: Section 4, Lemma 4.4 (lines 1828–1839), and display formulas at
  lines 1829, 1851, 1856, and 1934.
- **Discrepancy**:
  1. Condition `(C2)` (lines 614–618) asks for global Lipschitz continuity of the reaction
     functional $f$ on the full history Banach space $C([-\tau, 0], \mathbb{R})$. For the delayed
     logistic reaction $f(\psi) = \psi(-\tau)(1 - \psi(0))$, evaluating on constant histories
     $\hat{n}$ and $\widehat{n+1}$ gives $\operatorname{dist}(\hat{n}, \widehat{n+1}) = 1$
     while $|f(\widehat{n+1}) - f(\hat{n})| = 2n$, so $f$ is Lipschitz only on
     $C([-\tau, 0], [0, 1])$ (as verified in the proof at line 1831) rather than globally on
     $C([-\tau, 0], \mathbb{R})$. Clamping $u \mapsto \max(0, \min(1, u))$ outside $[0, 1]$ yields
     a globally Lipschitz reaction satisfying `(C1)`–`(C3)` that agrees identically with $f$ on
     all $[0, 1]$-valued profiles and traveling waves.
  2. Minor display typos in Section 4: line 1829 prints $f_c(\phi)\phi(-r)=(1-\phi(0))$ for
     $f_c(\phi) = \phi(-r)(1 - \phi(0))$; line 1851 prints $\Delta_1(\eta) = 0$ for
     $\Delta_r(\eta) = 0$; lines 1856 and 1934 swap $\xi$ and $\xi - r$ inside $\phi(1 - \phi)$
     while the proofs (lines 1873, 1883, 1942) evaluate $\phi(\xi - r)(1 - \phi(\xi))$ as in
     the delayed logistic profile ODE (Eq. `(4.2)`:
     $c\phi'''(\xi) + D\phi''(\xi) - c\phi'(\xi) + \phi(\xi - r)(1 - \phi(\xi)) = 0$).
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2510_22349.erratum_delayedLogistic_not_globally_lipschitz`
    (`Papers/arxiv_2510_22349/Errata.lean`): proves that `delayedLogisticReaction τ hτ` is not
    globally Lipschitz on `HistorySpace τ` and therefore violates `CondC2 c hc hτ 1 β` for all
    `c > 0`, `τ ≥ 0`, `β : ℝ`.
  - `Papers.arxiv_2510_22349.delayedLogisticReaction_lipschitzOn_Icc`,
    `delayedLogisticReaction_quasimonotone`, `delayedLogisticReactionClamped`, and
    `delayedLogisticClamped_condC1`–`delayedLogisticClamped_condC3`
    (`Papers/arxiv_2510_22349/Applications.lean`) verify the `[0, 1]`-restricted properties of the
    unclamped reaction, establish full `(C1)`–`(C3)` for the clamped reaction, and deduce
    existence of monotone traveling waves solving the original unclamped equation
    `delayedLogisticProfileODE` (`delayedLogistic_exists_travelingWave`).
