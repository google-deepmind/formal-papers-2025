# Lean 4 Formalization of `arXiv:2501.08146v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Yushen Huang and Yifan Sun, *Proximal Flow Inspired Multi-Step Methods* (`arXiv:2501.08146v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies in compiled mathematical claims and formulas in Yushen Huang and Yifan Sun, *Proximal Flow Inspired Multi-Step Methods* (`arXiv:2501.08146v1`), under the paper's standing assumptions, together with the verified Lean counterexamples and amended statements inside `namespace Papers.arxiv_2501_08146`.

### 1. Moreau Envelope Differentiability Step-Size Range (`dynsystem.tex`, line 208)

- **Compiled statement (`arXiv:2501.08146v1`, `dynsystem.tex`, line 208)**: States that for an `L`-smooth function `F`, the Moreau envelope `F_\beta` is continuously differentiable with gradient `\beta^{-1}(x - \mathrm{prox}_{\beta F}(x))` for `0 < \beta < L / 2`.
- **Counterexample (`moreauEnvelope_half_L_counterexample`)**: Taking `n = 1`, `L = 4`, `F(x) = 2 \sin^2(x_0)`, and `\beta = 1` gives `0 < \beta < L / 2 = 2`, yet `F_\beta` is non-differentiable (in particular, does not have derivative `0`) at `x_0 = \pi / 2`.
- **Repair (`hasGradientAt_moreauEnvelope_of_composite`)**: Holds under `0 < \beta` and `L \beta < 1` (i.e., `0 < \beta < 1 / L`).

### 2. Clarke Subdifferential Inclusion Along Closed Balls (`dynsystem.tex`, Lemma 2.3, line 338)

- **Compiled statement (`arXiv:2501.08146v1`, `dynsystem.tex`, line 338)**: States `\partial F(u) \subseteq \partial F(x)` for all `u` satisfying `\|u - x\| \le \varepsilon`.
- **Counterexample (`lemma2_3_strict_inclusion_counterexample`)**: For `F(x) = \frac{1}{2}\|x\|_2^2` (`n \ge 1`), `\partial F(\varepsilon e_0) = \{\varepsilon e_0\} \nsubseteq \{0\} = \partial F(0)` for every `\varepsilon > 0`.
- **Repair (`lemma2_3_clarkeGradSet_properties`)**: Replaced with upper hemicontinuity / `\delta`-thickening `\partial F(u) \subseteq \partial F(x) + \delta B(0, 1)` on small balls around `x`.

### 3. Log-Sum Penalty Proximal Map Formula (`dynsystem.tex`, Section 2.5, lines 500–503)

- **Compiled statement (`arXiv:2501.08146v1`, `dynsystem.tex`, lines 500–503)**: States the piecewise LSP proximal formula with nonzero branch `(|x_i| - \theta + \sqrt{(|x_i| + \theta)^2 - 4 \theta \beta}) / 2` under guard `x_i - \theta \ge \sqrt{(x_i + \theta)^2 - 4 \theta \beta}` and sign `\mathrm{sign}(x_i)` (with `0` otherwise).
- **Counterexamples**:
  1. `counterexample_lspProx_extra_theta`: At `\theta = 2`, `\beta = 1`, `x_0 = 10`, the extra `\theta` in `4\theta\beta` violates the guard `10 - 2 \ge \sqrt{136}` and produces `(8 + \sqrt{136})/2`, whereas the true proximal point is `4 + \sqrt{35}` with strictly smaller objective than `0`.
  2. `counterexample_lspProx_negative_coord`: At `\theta = 2`, `\beta = 1`, `x_0 = -10`, the un-abs'd guard `x_0 - \theta \ge \dots` fails (`-12 < 0`) and forces `0`, whereas the true proximal point is `-(4 + \sqrt{35})` (strictly smaller objective than `0`).
  3. `counterexample_lspProx_guard_insufficient`: Even with `|x_i|` and `4\beta`, at `\theta = 1`, `\beta = 10`, `x_0 = 6`, the guard `6 - 1 \ge \sqrt{49 - 40} = 3` holds, yet the positive stationary point `4` has strictly larger objective than `0`, so `\mathrm{prox}_{\beta F}(6) = 0`.
- **Repairs (`proxOp_lspLoss_eq_lspProxCoord_of_lt`, `proxOp_lspLoss_eq_zero_of_lt`, `proxOp_lspLoss_eq_zero_of_disc_le`, `proxOp_lspLoss_eq_zero_of_root_nonpos`)**: Compares the objective value at the outer root `|x_i| - \theta + \sqrt{(|x_i| + \theta)^2 - 4\beta}` directly against the value at `0`, covering both signs `x_i \ne 0` and unconditional collapse to `0` when `(|x_i| + \theta)^2 \le 4\beta` or the outer root is nonpositive.

### 4. Inner Proximal Gradient Step for Composite Splitting (`quadratic.tex`, Section 4.1, lines 34–43)

- **Compiled statement (`arXiv:2501.08146v1`, `quadratic.tex`, lines 34–43)**: Presents inner proximal gradient iteration `x^{(j+1)} = \mathrm{prox}_{\beta h}(x^{(j)} - \alpha (\nabla F(x^{(j)}) + \frac{1}{\beta}(x^{(j)} - \tilde{x}^{(k)})))` initialized at `x^{(0)} = x_*^{(k)}` without stating convexity of `f`.
- **Counterexamples**:
  1. `counterexample_proxGrad_nonconvex_f`: Without convexity of `f` (even for `L`-smooth `f` and `h = 0`), a single inner step need not be contractive toward `x_*^{(k)}`.
  2. `counterexample_proxGrad_beta_h_vs_alpha_h`: Using `\mathrm{prox}_{\beta h}` in place of `\mathrm{prox}_{\alpha h}` fails contraction on `EuclideanSpace ℝ (Fin 1)` with `f(x) = \frac{1}{2}x^2` and `h = \ell_1` (moreover, `\nabla F` does not exist globally for nonsmooth `h` such as `\ell_1`, so `\nabla f` is required).
  3. `counterexample_proxGrad_init_xStar`: Initializing `x^{(k,0)} = x_*^{(k)}` (a previous point distinct from `\tilde{x}^{(k)}` and `x_*^{(k+1)}`) fails `\gamma`-contractivity relative to `\|\tilde{x}^{(k)} - x_*^{(k+1)}\|`: for `f(z) = \frac{1}{4}z^2`, `h = 0`, `L = 1`, `\beta = 1`, `\alpha = 1/2`, `\tilde{x}^{(k)} = x_*^{(k+1)} = (0)`, and `x_*^{(k)} = (1)`, one step yields `(1/4) \ne (0)` so `1/4 > (1/2) \cdot 0`; initialization must be `\tilde{x}^{(k)}`.
- **Repair (`norm_proxGradIterate_sub_le`, `isApproxProxContractive_proxGradIterate`)**: Assumes `f` convex and `L`-smooth, `h` convex, inner step `x^{(j+1)} = \mathrm{prox}_{\alpha h}(x^{(j)} - \alpha(\nabla f(x^{(j)}) + \beta^{-1}(x^{(j)} - \tilde{x}^{(k)})))` with `0 < \alpha \le \beta / (\beta L + 1)` (`\alpha = \beta / (\beta L + 1)`), and initialization `x^{(0)} = \tilde{x}^{(k)}`.

### 5. Quadratic Inner Step Size, Offset Matrix `B`, and Spectral Radius (`quadratic.tex`, Section 4.2, lines 64–114)

- **Compiled statements (`arXiv:2501.08146v1`, `quadratic.tex`, lines 64–114)**:
  1. Line 64 sets the optimal inner step size to `\alpha = \beta / (2 + \beta L)`.
  2. Line 77 writes `B := (\beta / \alpha) \sum_{j=1}^m A^{j-1}`.
  3. Lines 108–114 bound companion powers using `(\mathrm{Re}\,\lambda_{\max}(M))^k` instead of spectral radius `\rho(M)^k`.
- **Counterexamples**:
  1. `counterexample_quad_stepSize_line64`: At `Q = (1/10) I`, `L = 1`, `\beta = 1`, `\tilde{x} = (1)` on `EuclideanSpace ℝ (Fin 1)` (where `x_* = (10/11)` and `\|\tilde{x} - x_*\| = 1/11`), the step `\alpha_{\mathrm{typo}} = \beta / (2 + \beta L) = 1/3` produces `(29/30)` with residual `19/330`, exceeding `(1 - 1 / (\beta L + 1)) \|\tilde{x} - x_*\| = 1/22` (contraction ratio `19/30` vs `1/2`), whereas `\alpha_{\mathrm{opt}} = 2\beta / (2 + \beta L)` achieves `L\beta / (2 + \beta L) \le 1 - 1 / (\beta L + 1)`.
  2. `counterexample_quadStepB_line77`: On `EuclideanSpace ℝ (Fin 1)` with `Q = I`, `\beta = 1`, `\alpha = 1/2`, `m = 1`, the true `1`-step affine offset coefficient is `\alpha / \beta = 1/2`, whereas `(\beta / \alpha) I = 2 I` gives the wrong point.
  3. `counterexample_bdf2_spectralRadius_gt_re`: For BDF2 (`\xi = (-1/3, 4/3)`) on `EuclideanSpace ℝ (Fin 1)` with `Q = I`, `\beta = 1`, `\alpha = 1/2`, `m = 1`, the companion eigenvalues are complex conjugates `\mu = 1/3 \pm i\sqrt{2}/6` with `\mathrm{Re}\,\mu = 1/3 < \|\mu\| = 1/\sqrt{6}`, so `(\mathrm{Re}\,\lambda_{\max})^k = (1/3)^k` underestimates the actual asymptotic magnitude `\rho(M)^k`.
- **Repairs**: `norm_quadStepA_le_optimal`, `quad_inner_iterate_eq`, `isApproxProxContractive_quad_optimal`, `tendsto_quadState_zero_of_spectralRadius_lt_one`, and `tendsto_quad_inner_iterate_zero_of_spectralRadius_lt_one`.

### 6. Sublinear Window Bound, Non-expansiveness, and General Convergence (`theoretical.tex`, Section 5)

- **Compiled statements (`arXiv:2501.08146v1`, `theoretical.tex`, lines 93–623)**:
  1. **Lemma 5.1 (`lem:sublinearseq`, lines 93–157)**: Omits `0 \le a_k` when weights `\xi` are signed, writes `k` in place of `\tau` in `\sum_{i=1}^\tau |\xi_i|` (lines 102–103), and writes ceiling `\lceil k/\tau \rceil` or `\lceil (k+1)/\tau \rceil` / `[\frac{k+1}{\tau}]` in place of floor `\lfloor k/\tau \rfloor` (propagated across Lemma 5.1 lines 103, 106, 136, Theorem 5.3 proof line 218, Theorem 5.4 statement line 244 and proof line 260, and Theorem 5.7 line 429; Remark lines 154–157 also writes `i_{[\frac{n}{\tau}]}`).
     - *Counterexamples*: `counterexample_lemma_sublinear_signed`, `counterexample_ceil_exponent_exact_and_inexact`.
     - *Repairs*: `sublinear_seq_chain`, `sublinear_seq_bound_of_weights`, `exactPPM_signedWeights_rate`, `inexactPPM_stronglyConvex_rate`.
  2. **Lemma 5.5 (`lem:nonexpensive`, lines 274–279)**: States strict inequality `<` and factor `1 / (1 - \beta \mu)` opposite to the `\mu \le 0` convention.
     - *Counterexample*: `counterexample_lemma_nonexpensive_strict` (counterexample to strict `<` both identically at `x = y` and by attaining equality for distinct points `vec1 1 \ne vec1 0` on `F(z) = -\frac{1}{2}\|z\|^2`).
     - *Repair*: `prox_lipschitz_weaklyConvex`, `prox_lipschitz_weaklyConvex_negMu`.
  3. **Theorem 5.6 (`th:Non_convex_conv`, lines 288–316)**: Writes `1 / (1 - \mu \beta)` for `\mu < 0` and indexes the minimum over `0 \le s \le k` (also line 509 in Theorem 5.8).
     - *Counterexamples*: `counterexample_weaklyConvex_stationarity_sign`, `counterexample_weaklyConvex_min_window_zero`.
     - *Repair*: `exactPPM_weaklyConvex_stationarity` with `(1 + \beta \mu)` and shifted post-history window `\tau + 1 \le s \le \tau + k`.
  4. **Theorem 5.7 (`th:approx-strongly-convex`, lines 425–450)**: Line 429 omits `\eta = \sum_{i=1}^\tau |\xi_i|` on the `\gamma` term (writing `\gamma + (1 + \gamma)\eta/(1 + \beta\mu)` instead of `\gamma\eta + (1 + \gamma)\eta/(1 + \beta\mu)`, alongside the ceiling exponent `\lceil(k+1)/\tau\rceil`), which yields line 433's overly permissive convergence threshold `\gamma < (\beta \mu - \eta + 1)/(\beta \mu + \eta + 1)` instead of `\gamma < (1 + \beta\mu - \eta)/(\eta(2 + \beta\mu))`.
     - *Counterexample*: `counterexample_inexact_stronglyConvex_bdf2` shows divergence for BDF2 (`\eta = 5/3`) under the un-weighted criterion, as well as ceiling exponent failure.
     - *Repair*: `inexactPPM_stronglyConvex_rate`, `inexactPPM_stronglyConvex_rate_lt` with factor `\gamma \eta + (1 + \gamma)\eta / (1 + \beta \mu)`.
  5. **Theorem 5.8 (`th:Nonconvex_approx_conv`, lines 492–623)**: Omits global `L`-smoothness of `F`, writes `\mu` instead of `L` in `(1 + \gamma^2(1 + \beta\mu)^2)\delta_*`, uses `\|D_k\| \le \gamma(1 + \beta L)\|C_k\|` instead of `\frac{\gamma(1 + \beta L)}{1 - \gamma}\|C_k\|` (false even for `\tau = 1` on `F(x) = \frac{1}{2}\|x\|^2`), drops a factor of `2` on the `\delta / \beta^2` initial-difference term in lines 582 and 612, and indexes `0 \le s \le k` in line 509.
     - *Counterexample*: `counterexample_inexact_weaklyConvex_tau1`.
     - *Repair*: `inexactKappa`, `inexactCoeffDelta`, and `inexactPPM_weaklyConvex_stationarity`.

### 7. Alternating Projections and Heavy-Ball Acceleration (`altproj_proof.tex`, Section 7)

- **Compiled statements (`arXiv:2501.08146v1`, `altproj_proof.tex`, lines 13–222)**:
  1. **Line 13**: Claims eigenvalues of orthogonal projections lie in `\{-1, 1\}`.
     - *Counterexample*: `counterexample_projMap_eigenvalue_line13` (`0` is an eigenvalue, `-1` never is).
     - *Repair*: `eigenvalues_projMap_zero_or_one` (spectrum `\subseteq \{0, 1\}`).
  2. **Line 24**: Defines `\rho := \min_{i:\Lambda_{ii} \ne 0} (1 - \Lambda_{ii})`, which vanishes when `C₁ ∩ C₂ \ne \{0\}` (`\Lambda_{ii} = 1`).
     - *Counterexample*: `counterexample_conditionGap_nonzero_eig_line24`.
     - *Repair*: `altProjConditionGap` (`\min \{1 - \lambda : \lambda < 1\}`, or `1` if `C₁ \le C₂`).
  3. **Line 28**: Writes `\|r^{(k)}\| \le \rho ((1 - \rho)^k + O((1 - \rho)^{k-1})) \|x^{(0)}\|`, failing prefactor `\rho` at `k = 0`.
     - *Counterexample*: `counterexample_vanilla_prefactor_line28` on a 4D two-eigenvalue witness.
     - *Repair*: `vanillaAltProj_residual_bound`.
  4. **Lines 34, 39, 156–158 (Lemma 7.1)**: Reverses polynomial coefficients as `(\xi_2, \dots, \xi_\tau, \xi_1)` and writes rate `O(\exp(-\eta k))` for root modulus `\eta`.
     - *Counterexamples*: `counterexample_lemma7_1_reversed_coeff_order`, `counterexample_lemma7_1_rate_exp_neg_eta`.
     - *Repairs*: `lemma7_1_multistep_spectral_convergence`, `lemma7_1_multistep_exp_decay` with rate `O(\eta^k) = O(\exp((\log \eta) k))`.
  5. **Lines 177, 181, 222 (Theorem 7.2)**: States weights `((-\rho + \sqrt{\rho})/(1-\rho), (1-\sqrt{\rho})/(1-\rho))`, drops the Jordan-block prefactor `(1 + c k)` in `O((1 - \sqrt{\rho})^k)`, and identifies BDF2 with `\rho = 3/4` instead of `\rho = 1/4` (`\lambda = 1 - \rho = 3/4`).
     - *Counterexamples*: `counterexample_theorem7_2_eq177_weights`, `counterexample_theorem7_2_eq181_missing_prefactor`.
     - *Repairs*: `heavyBallWeights`, `heavyBallWeights_quarter_eq_bdf2`, `theorem7_2_heavyBall_asymptotic`, `theorem7_2_heavyBall_nonasymptotic`.

## Source & Attribution

- **Title**: *Proximal Flow Inspired Multi-Step Methods*
- **Author(s)**: Yushen Huang, Yifan Sun
- **Copyright**: Copyright © 2025 Yushen Huang, Yifan Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08146 (`arXiv:2501.08146v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and problem formulations across Sections 2, 3, 4, 5, 6, and 7 (`dynsystem.tex`, `bdf_system.tex`, `quadratic.tex`, `theoretical.tex`, `numerical.tex`, `altproj_proof.tex`) of `arXiv:2501.08146v1` are formalized inside `namespace Papers.arxiv_2501_08146` under standard Lean axioms. Section 6 (`numerical.tex`) also contains empirical convergence plots and numerical experiments on synthetic datasets, which are non-theorem experimental evaluations outside formal theorem proving; the mathematical optimization problems and operator formulations in Section 6 (LASSO, log-sum penalty, alternating projections, and matrix factorization alternating minimization) are formalized in `BDFQuadratic.lean`. Where the source preprint contains statement discrepancies or omitted hypotheses under its standing assumptions, exact amended theorems are proved and counterexamples on canonical Euclidean spaces are recorded in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2501_08146.lean`: Top-level re-export entrypoint importing all section modules.
- `Papers/arxiv_2501_08146/Defs.lean`: Core paper definitions (`proxOp`, `bdfMixWindow`, `multistepMix`, `bdf1StepScale`–`bdf4Weights`, `IsApproxProxContractive`, `IsExactMultiStepPPM`, `IsInexactMultiStepPPM`, `l1Norm`, `lspLoss`, `vec1`).
- `Papers/arxiv_2501_08146/ProximalFlow.lean`: Section 2 (`dynsystem.tex`), covering smooth/weakly convex regularity, proximal flow well-definedness (`proposition2_1_proxflow_well_defined`), Moreau–Yosida gradient identity (`hasGradientAt_moreauEnvelope_of_composite`), Clarke subdifferential upper hemicontinuity (`lemma2_3_clarkeGradSet_properties`), EVI/Carathéodory flow well-posedness (`proximalFlow_existsUnique`), stationarity equivalence (`theorem2_5_stationary`), and Examples 1–4 (`example1_smooth`, `example2_quadratic` also realizing Sec. 4.2 `quadratic.tex`, `example3_l1`, and `example4_lasso` also realizing Sec. 6.1 `numerical.tex`).
- `Papers/arxiv_2501_08146/ProximalFlow/LspExample.lean`: Section 2.5 (`dynsystem.tex`), covering the log-sum penalty (LSP) composite splitting, global trajectory existence, sharp piecewise proximal evaluation (`proxOp_lspLoss_eq_lspProxCoord_of_lt`, `proxOp_lspLoss_eq_zero_of_lt`, `proxOp_lspLoss_eq_zero_of_disc_le`, `proxOp_lspLoss_eq_zero_of_root_nonpos`), and flow discontinuity at `0`.
- `Papers/arxiv_2501_08146/BDFQuadratic/MultistepApprox.lean`: Sections 3 and 4.1 (`bdf_system.tex`, `quadratic.tex`), covering BDF1–BDF4 linear multistep realization, order-4 consistency of BDF4 (`isConsistentOfOrder_bdf4`), `O(α^τ)` truncation bounds, and `(1 - 1/(β L + 1))^m` inner proximal-gradient contraction (`isInexactMultiStepPPM_proxGradIterate`).
- `Papers/arxiv_2501_08146/BDFQuadratic.lean`: Sections 4.2 and 6 (`quadratic.tex`, `numerical.tex`), covering optimal quadratic inner contraction (`norm_quadStepA_le_optimal`, `isApproxProxContractive_quad_optimal`), lifted block companion system, Gelfand spectral-radius convergence (`tendsto_quadState_zero_of_spectralRadius_lt_one`, `tendsto_quad_inner_iterate_zero_of_spectralRadius_lt_one`), and LASSO / LSP / alternating-projection / matrix-factorization formulations (`proximalMap_lassoPenalty_eq_softThreshold`, `multiStepProxGradNext_lasso_eq`, `isWeaklyConvex_lspObj`, `proxGradMap_lsp_eq`, `tendsto_proximalMap_erealIndicator_nhdsGT_zero`, `existsUnique_altMinStep1_matFactObj`, `existsUnique_altMinStep2_matFactObj`, `eq_altMinStep1_matFactObj_iff`, `eq_altMinStep2_matFactObj_iff`).
- `Papers/arxiv_2501_08146/GeneralConvergence.lean`: Section 5 (`theoretical.tex`) re-export module:
  - `GeneralConvergence/Exact.lean`: Sections 5.1–5.3 (`sublinear_seq_chain`, `sublinear_seq_bound_of_weights`, `exactPPM_stronglyConvex_rate`, `exactPPM_signedWeights_rate`, `prox_lipschitz_weaklyConvex`, `exactPPM_weaklyConvex_stationarity`, and counterexamples).
  - `GeneralConvergence/Inexact.lean`: Section 5.4 (`inexactPPM_stronglyConvex_rate`, `inexactPPM_stronglyConvex_rate_lt`, `inexactPPM_weaklyConvex_stationarity`, counterexamples, and 2D BDF2 witnesses).
- `Papers/arxiv_2501_08146/AlternatingProjections.lean`: Section 7 (`altproj_proof.tex`) re-export module:
  - `AlternatingProjections/Spectral.lean`: Spectral decomposition of `(Π₁ Π₂)|_{C₁}`, conditioning gap `altProjConditionGap`, and vanilla convergence (`vanillaAltProj_residual_bound`).
  - `AlternatingProjections/Multistep.lean`: Multi-step alternating projection recurrence, Schur-complement determinant factorizations (`det_companionBlockMatrix_sub_smul_one`), and `lemma7_1_multistep_spectral_convergence`.
  - `AlternatingProjections/HeavyBall.lean`: Two-step Chebyshev / heavy-ball acceleration (`theorem7_2_heavyBall_asymptotic`, `theorem7_2_heavyBall_nonasymptotic`), 2D/4D subspace witnesses, and counterexamples.
