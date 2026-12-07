# Learning When to Restart: Nonstationary Newsvendor from Uncensored to Censored Demand

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`Papers.arxiv_2509_18709`) of Xin Chen, Jiameng Lyu, Shilin Yuan, and Yuan
Zhou, *"Learning When to Restart: Nonstationary Newsvendor from Uncensored to Censored Demand"*
(`arXiv:2509.18709v1`, 2025).

## Formalization Notes

The notes below record discrepancies between compiled statements in
`main.tex` (`arXiv:2509.18709v1`, *"Learning When to Restart:
Nonstationary Newsvendor from Uncensored to Censored Demand"* by Xin Chen, Jiameng Lyu, Shilin
Yuan, and Yuan Zhou) and what holds mathematically, together with Lean counterexamples and sharp
amended statements formalized under `Papers.arxiv_2509_18709`.

### 1. Quadratic newsvendor gradient CDF-sensitivity constant (Lemma 11.4 (6))

* **Source location**: `main.tex`, Lemma 11.4 part (6)
  (Appendix B.1, line 2410; loss definition at line 1116).
* **Note**: Part (6) states that the quadratic newsvendor gradient `g(x, d) = 2a(x - d)` on
  `[0, \bar{x}]` satisfies the CDF-Lipschitz condition with constant `L_g = 2 a \bar{x}^2`.
  Because `∫ d dG = \bar{x} - ∫_{[0,\bar{x}]} F_G(y) dy`, changing `F_G` by `ε` alters `∫ d dG` by at
  most `\bar{x} ε`, so `|𝔼_G[g(x, D)] - 𝔼_{G'}[g(x, D)]| ≤ 2 a \bar{x} \|F_G - F_{G'}\|_∞`, not
  `2 a \bar{x}^2`. For `\bar{x} < 1` (e.g. `a = 1`, `\bar{x} = 1/2`, evaluated at `x = 0`), Dirac
  demands `G = δ_0` and `G' = δ_{1/2}` give gradient difference `1 > 1/2 = 2 a \bar{x}^2 · 1`.
* **Counterexample and formalization**: `not_quadGrad_cdfLip_xBar_sq` in [`AppVerify.lean`](Papers/arxiv_2509_18709/AppVerify.lean)
  refutes `L_g = 2 a \bar{x}^2`; `abs_integral_quadGrad_sub_le` and `hasCdfLipGrad_quadGrad` prove
  the sharp constant `L_g = 2 a \bar{x}`.

### 2. Linear newsvendor empirical subgradient oracle requires distinct interior demands (Lemma 11.4 (5))

* **Source location**: `main.tex`, Lemma 11.4 part (5)
  (Appendix B.1, lines 2409, 2414, 2422, and 2442).
* **Note**: Compiled `main.tex:2409` and `2414` restrict `\epsilon ≥ (h + b) / (j - i + 1)`
  and `main.tex:2442` states that the empirical optimal solution satisfies
  `\hat{g}_{i,j}(x^*_{i,j}) ≤ (h + b) / (j - i + 1)` (without absolute values around
  `\hat{g}_{i,j}(x^*_{i,j})`), after which `main.tex:2422` deduces Theorem 3.2
  from Theorem 5.2. Three issues arise:
  1. Even at the threshold `(h + b) / (j - i + 1)`, the bound fails without pairwise-distinct
     interior demands `D_k ∈ (0, \bar{x})`: for repeated atom `D_k ≡ 1/2` over `s = 0, t = 2` with
     `h = b = 1`, `\bar{x} = 1`, every `x ∈ [0, 1]` has `|\hat{g}_{0,2}(x)| = 1 > 2/3 = (h+b)/3`.
  2. Line 2442 writes `\hat{g}_{i,j}(x^*_{i,j}) ≤ (h + b) / (j - i + 1)` without `|·|`.
  3. Because `\epsilon` is restricted to `≥ (h + b) / (j - i + 1)` rather than quantified over
     all `\epsilon > 0`, Assumption 5.5 (`IsGradOptOracle`) does not
     literally hold for the linear newsvendor problem when invoking Theorem 5.2 at line
     2422.
* **Counterexample and formalization**: `not_exists_empGradInterval_newsvendorSubgrad_le` and
  `not_exists_gradOptOracle_newsvendorSubgrad` in [`AppVerify.lean`](Papers/arxiv_2509_18709/AppVerify.lean) refute the
  unrestricted `(h + b) / (t - s + 1)` bound and universal `IsGradOptOracle`; `linGradEmpOracle_norm_le`
  ([`AppVerify.lean`](Papers/arxiv_2509_18709/AppVerify.lean)) proves the `(h + b) / (t - s + 1)` bound for pairwise-distinct
  demands in `(0, \bar{x})`, and `measure_compl_mem_Ioo_and_pairwise_ne_eq_zero` /
  `thm_uncensored_nvp_ub_pl` ([`Newsvendor.lean`](Papers/arxiv_2509_18709/Newsvendor.lean)) prove the uncensored PL regret
  bounds directly under `IsGlobalMinSep`.

### 3. Random-capacity differentiability requires continuous CDF and variance/Jacobian clarification (Section 5.3.2, Appendix B.2)

* **Source location**: `main.tex`, Appendix B.2 (lines 2493–2517).
* **Note**: Computing `\varphi'(x) = 1 - G_Z(x)` for `\varphi(x) = 𝔼[\min\{x, Z\}]` and
  differentiating `f_t(x) = 𝔼[a(\min\{x, Z\} - D)^2]` implicitly requires continuity of `G_Z`
  (`Continuous (cdf (μ.map Z))`). For atomic `Z ≡ 1/2` under `Measure.dirac ()` with `D ≡ 0`,
  `a = 1`, `\bar{x} = 1`, both `\varphi(x) = \min(x, 1/2)` and `f_t(x) = \min(x, 1/2)^2` fail to be
  differentiable at `x = 1/2 ∈ [0, 1]`. Additionally, line 2513 writes
  `\partial^2 h_t / \partial y^2 = 2 / (1 - G_Z(x)) = 2 / \P[Z ≥ \bar{x}]`, conflating an upper
  bound on the inverse derivative (`(1 - G_Z(x))^{-1} ≤ \P[Z ≥ \bar{x}]^{-1}`, bounding `\|J(u)\|`)
  with strong convexity (`2 / (1 - G_Z(x)) ≥ 2`, giving `\gamma = 2a` for `f_t ∘ \varphi^{-1}` on
  `[0, \varphi(\bar{x})]`).
* **Counterexample and formalization**: `not_differentiableAt_capTransform_atomic`
  ([`AppLemmas.lean`](Papers/arxiv_2509_18709/AppLemmas.lean)) and `not_hasGradientAt_capObj_atomic`
  ([`AppVerify.lean`](Papers/arxiv_2509_18709/AppVerify.lean)) refute atomic differentiability; `hasDerivAt_capTransform`,
  `hasDerivAt_capTransformInv`, `isTransformedStronglyConvex_capObj`, `capObj_pl_inequality`
  ([`AppLemmas.lean`](Papers/arxiv_2509_18709/AppLemmas.lean)) and `hasGradientAt_capObj`, `capObj_pl_inequality_explicit`
  ([`AppVerify.lean`](Papers/arxiv_2509_18709/AppVerify.lean)) prove transformed strong convexity, exact gradient, and PL
  inequality on all of `[0, \bar{x}]` under `Continuous (cdf (μ.map Z))`.

### 4. Boundary term `+ 2 C_f (S + 1)` and `S = 0` denominator in Theorems 5.2 (1), 3.2 (1), and 4.2 (1)

* **Source location**: `main.tex`, Theorems 5.2 (1)
  (Section 5.2, line 1090), 3.2 (1) (Section 3.2, line 608), and
  4.2 (1) (Section 4.3, line 863).
* **Note**:
  1. Theorem 5.2 (1) prints `+ C_f (S + 1)` rather than `+ 2 C_f (S + 1)`. At both
     the initial period `l_\tau` and the change-detection boundary step `e_\tau - 1` of an epoch,
     the bounded-problem guarantee contributes `C_f` per boundary step (`2 C_f` per epoch). For
     `S = 0`, `T = 2`, `X = [-1, 1]`, `F(x, d) = 2x^2 - 1`, `G_t = δ_0`, `μ_{PL} = 1/4`,
     `L_g = 0`, `C_f = 1`, `x_0 = 1`, and `δ = 1/2`, Algorithm 3 incurs regret
     `2 > 1 = C_f (S + 1)` with probability `1`.
  2. All three PL switch-number statements print `1 + \ln(T / S)`, which is undefined at `S = 0`
     (single stationary epoch). Replacing the denominator with `\max(S, 1)` matches the single-epoch
     harmonic bound `1 + \ln T` at `S = 0` and agrees with `T / S` for `S ≥ 1`.
* **Counterexample and formalization**: `not_thm_pl_ub_switch_single_Cf` in [`GeneralPL.lean`](Papers/arxiv_2509_18709/GeneralPL.lean)
  refutes `+ C_f (S + 1)`; `thm_pl_ub_switch`, `thm_pl_ub`, `expected_regret_pl_ub`
  ([`GeneralPL.lean`](Papers/arxiv_2509_18709/GeneralPL.lean)), `thm_uncensored_nvp_ub_pl` ([`Newsvendor.lean`](Papers/arxiv_2509_18709/Newsvendor.lean)),
  and `thm_censored_nvp_ub_pl` ([`Censored.lean`](Papers/arxiv_2509_18709/Censored.lean)) prove the amended bounds with
  `+ 2 C_f (S + 1)` and `\max(S, 1)`.

### 5. Total-variation logarithmic dependence in PL-regime upper bounds (Theorems 5.2 (2), 3.2 (2), and 4.2 (2))

* **Source location**: `main.tex`, Theorems 5.2 (2)
  (line 1094), 3.2 (2) (line 611), and
  4.2 (2) (line 866).
* **Note**: All three statements print `\ln T \ln^{1/2}(2 T^2 / \delta)` (which also vanishes at
  `T = 1` without `1 +`), whereas the PL squared-gradient sum yields `(1 + \ln T) \ln(2 T^2 / \delta)`.
  * For general and uncensored NSAA on stationary `Uniform[0, 1]` demand at `T = 2^{50}` with
    `\delta = \exp(-2T)` (or `\delta = (1/8)^T`), the event that all `T` demands fall in
    `[0, 1/4]` has probability `4^{-T} ≫ δ`, confining non-initial iterates to `[0, 1/4]` and
    causing `Ω(T)` regret exceeding `O(T^{1/3} (\ln T) \ln^{1/2}(2 T^2 / \delta))`.
  * For sequential censored-feedback repaired Algorithm 2 (`alg2RepCensoredDecision`) on stationary
    `Uniform[0, 1]` demand at `T = 2^{40}` with `\delta = \exp(-T)`, on `goodEvent` (probability
    `≥ 1 - δ > 1/2`), `L = \ln(2 T^2 / δ) ≥ T` prevents active-set elimination and restarts at every
    period so `x_t ≡ 1`, incurring regret `T / 4` strictly exceeding both `\ln T \ln^{1/2}(2 T^2 / δ)`
    and `(1 + \ln T) \ln^{1/2}(2 T^2 / δ)`.
* **Counterexample and formalization**:
  * [`GeneralPL.lean`](Papers/arxiv_2509_18709/GeneralPL.lean): `not_thm_pl_ub_tv_sqrt_log`; repaired `thm_pl_ub_tv`.
  * [`Newsvendor.lean`](Papers/arxiv_2509_18709/Newsvendor.lean): `not_thm_uncensored_nvp_ub_pl_tv_sqrt_log`; repaired `thm_uncensored_nvp_ub_pl_tv`.
  * [`Censored.lean`](Papers/arxiv_2509_18709/Censored.lean): `not_thm_censored_nvp_ub_pl_sqrt_log_printed` and
    `not_thm_censored_nvp_ub_pl_sqrt_log`; repaired `thm_censored_nvp_ub_pl` and
    `thm_censored_nvp_ub_pl_lostSale`.

### 6. Minimax lower-bound domain guards, scaling, and Section 3.3 / Appendix proof typos (Theorems 3.3 and 3.4)

* **Source location**: `main.tex`, Section 3.3 (lines 640–669) and
  Appendices (lines 1393, 1426–1430, 1434, 1447, 1456–1472, 1516, 1519).
* **Discrepancies**:
  1. **Domain and budget bounds in Theorem 3.3 (lines 640–649)**: Because dynamic regret on
     `[0, \bar{x}]` is at most `2 \bar{x} T`, the unscaled lower bounds fail when `\bar{x} < 4`
     (the two-mode construction requires support `[0, 4]`), when `S > T`, or when `V > T`.
  2. **Scaling, budget guard, and collapse at `\alpha \bar{x} = 1` in Theorem 3.4 (lines 656–669)**:
     Part (1) and Part (2) scale by `\bar{x}` for general `( \bar{x}, \alpha )` satisfying
     `0 < \bar{x}, \alpha` and `\alpha \bar{x} ≤ 1/2` (and Part (2) requires `V ≤ T`); when
     `\bar{x} < 1` the unscaled bound fails, and when `\alpha \bar{x} = 1` (permitted by line 505),
     `\alpha`-global minimal separation forces every demand distribution to be `Uniform[0, \bar{x}]`,
     collapsing minimax regret to `0`. Also line 656 writes "PDF" where the inequality refers to
     the derivative of the CDF.
  3. **Appendix proof discrepancies**:
     * Lines 1393 and 1519 report `\mathrm{TV}(D_a, D_b) = 4\epsilon` under the `1/2`-normalized
       convention of line 304 (actual `probTvDist` is `2\epsilon`, so the variation budget remains
       satisfied).
     * Lines 1426 and 1430 omit the `+ \theta` shift in `l_1(\theta) = 3/24 + \theta` and misplace
       `+ 1` inside `\cos(w_2(r_1(\theta) - x) + 1)`; lines 1434 and 1447 write integration limits
       `[-\alpha/20, \alpha/20]` and class `\mathcal{D}_S^{(1)}`.
     * Lines 1456–1472 define two-piece densities on `[0, 2]` with minimum `1/2 - \epsilon < 1/2`,
       violating both `[0, 1]` support and `\alpha = 1/2` minimal separation; line 1516 writes
       prefactor `\epsilon / 64` instead of `\epsilon^2 / 64`.
* **Counterexample and formalization**: [`LowerBoundErrata.lean`](Papers/arxiv_2509_18709/LowerBoundErrata.lean) proves the six
  counterexamples (`not_thm_lb_cxv_switch_small_xBar`, `not_thm_lb_cxv_switch_S_gt_T`,
  `not_thm_lb_cxv_tv_V_gt_T`, `not_thm_lb_str_switch_alpha_xBar_eq_one`, `not_thm_lb_str_tv_V_gt_T`,
  `not_thm_lb_str_tv_small_xBar`), the `\alpha \bar{x} = 1` collapse
  (`cdf_eq_uniform_of_alpha_mul_xBar_eq_one`, `minimax_regret_eq_zero_of_alpha_mul_xBar_eq_one`), and
  the scaled theorems (`thm_lb_str_switch_scaled*`, `thm_lb_str_tv_scaled*`);
  [`LowerBoundStrongBase.lean`](Papers/arxiv_2509_18709/LowerBoundStrongBase.lean) and
  [`LowerBoundStrong.lean`](Papers/arxiv_2509_18709/LowerBoundStrong.lean) supply clean `[0, 1]` raised-cosine and smooth
  sinusoidal `1 ± 2ε sin(2πx)` proofs.

### 7. Censored newsvendor Algorithm 2, epoch bound (Lemma 10.2), and regret guarantees (Theorems 4.1 and 4.2)

* **Source location**: `main.tex`, Algorithm 2
  (Section 4.1), Lemma 10.2 (Section 10), and Theorems
  4.1 and 4.2 (Section 4.3).
* **Discrepancies**:
  1. **Unattained maximum `\max X_t`**: Algorithm 2 defines `x_t = \max X_t` on
     `X_t ⊆ [0, \bar{x}]`, which is unattained when `X_t` is open on the right; using `\mathrm{sSup}\, X_t`
     resolves attainability.
  2. **Discrete / non-continuous demand under Theorem 4.1 and
     Lemma 10.2**: Section 4.3 omits a continuous-CDF assumption on `D_t` in
     Theorem 4.1 (`Continuous (cdf (G t))` is required even for repaired
     `alg2Rep`, `alg2RepCensored`, and discrete lost-sale `alg2RepLostSale`). For deterministic
     demand `D_t ≡ 0` (`S = 0`, `V = 0`, `h = b = 1`, `\bar{x} = 1`, `\delta = 1/3`), once
     `1 > 2(h + b)\sqrt{\ln(2 T^2 / \delta) / (t - l_\tau + 1)}`, the filtered set `X'_{t+1}`
     becomes empty, triggering spurious restarts (`numParts > S + 1` at `T = 200`, refuting
     Lemma 10.2 even for repaired Algorithm 2) and keeping `x_t = 1` under literal
     Algorithm 2 so regret equals `T` at `T = 2^{36}`.
  3. **One-sided candidate elimination fails even under continuous `IsGlobalMinSep` demand**:
     Literal Algorithm 2 filters `X_t` solely by the upper threshold
     `\hat{g}_{l_\tau, t}(y) ≤ 2(h+b)\sqrt{\ln(2T^2/\delta)/(t - l_\tau + 1)}` (which fails to
     restart when an upward regime shift leaves `\mathrm{sSup}\, X'_{t+1}` with strongly negative
     empirical gradient) and restricts KS detection to `[0, x_t]`. On a two-regime continuous
     `10^{-6}`-globally minimally separated demand sequence on `[0, 1]` (`h = 4000`, `b = 1`,
     `\alpha = 10^{-6}`, `\delta = 1/3`, `T = 10^{26}`, single switch `S = 1`, `V ≤ 1` at
     `t = 1,250,000`), on `goodEvent` literal Algorithm 2 (`alg2Raw` and sequential
     censored-feedback `alg2RawCensored`) locks `x_t ≤ 1/2` after `t = 1,250,000` and incurs
     linear regret `≥ (T - 1,250,000)/10`, giving a counterexample to all bounds of
     Theorem 4.1 and Theorem 4.2.
* **Counterexample and formalization**:
  * [`CensoredBase.lean`](Papers/arxiv_2509_18709/CensoredBase.lean): `not_alg2Raw_censored_discrete_zero_epoch`
    (uncensored-input `alg2RawDecision`), `not_alg2RawCensored_discrete_zero_epoch` (sequential
    censored-feedback `alg2RawCensoredDecision`), `not_alg2Raw_censored_discrete_zero`
    (`alg2RawDecision`), and `not_alg2RawCensored_discrete_zero` (`alg2RawCensoredDecision`).
  * [`CensoredWitness.lean`](Papers/arxiv_2509_18709/CensoredWitness.lean): `not_alg2Raw_censored_continuous_minSep`
    (uncensored-input `alg2RawDecision`) and `not_alg2RawCensored_continuous_minSep` (sequential
    censored-feedback `alg2RawCensoredDecision`).
  * [`CensoredAlg.lean`](Papers/arxiv_2509_18709/CensoredAlg.lean): `alg2RepCensoredDecision` (sequential censored feedback
    `min x (D_k ω)`), `alg2RepLostSaleDecision` (discrete lost-sale `(min x (D_k ω), decide (x < D_k ω))`),
    symmetric lower-gradient restart repair, `alg2RepCensored_numParts_le_*`,
    `alg2RepLostSale_numParts_le_*`, and `not_alg2Rep_discrete_zero`.
  * [`CensoredGeneral.lean`](Papers/arxiv_2509_18709/CensoredGeneral.lean) & [`Censored.lean`](Papers/arxiv_2509_18709/Censored.lean):
    `thm_censored_nvp_ub_general`, `thm_censored_nvp_ub_general_lostSale`,
    `thm_censored_nvp_ub_pl`, `thm_censored_nvp_ub_pl_lostSale`, and their `expected_regret_*`
    corollaries.

## Source & Attribution

- **Title**: *Learning When to Restart: Nonstationary Newsvendor from Uncensored to Censored Demand*
- **Author(s)**: Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou
- **Copyright**: Copyright © 2025 Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18709 (`arXiv:2509.18709v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results compile in Lean 4 (`v4.36.0`) strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using shared upstream carriers from `Mathlib`, `TauCeti`, and
`PaperLib` (`probTvDist`, `kolmogorovSmirnovDist`, `avgLaw`, DKW concentration,
Bretagnolle–Huber and minimax two-hypothesis lower bounds, and Van Trees' Bayesian Cramér–Rao
inequality).

* **Faithful theorem & proof scope**: Formalizes the nonstationary newsvendor problem formulation
  (Sections 1–2), uncensored SAA-with-restarts algorithm and both general and `α`-global minimal
  separation regret upper bounds (Sections 3.1–3.2), minimax lower bounds for general
  continuous-CDF instances (Theorem 3.3 with `4 ≤ xBar`, `S ≤ T`, `V ≤ T`) and
  `α`-globally minimally separated instances (Theorem 3.4 at `xBar = 1, α = 1/2`, scaled
  to `0 < xBar, α` with `α * xBar ≤ 1/2`, plus sharpness collapse at `α * xBar = 1`) (Section 3.3),
  censored demand simulation equivalences, discrete and continuous `IsGlobalMinSep` impossibility
  counterexamples to literal Algorithm 2 (`alg2Raw` and sequential censored-feedback
  `alg2RawCensored`), repaired Algorithm 2 in both sequential censored-feedback (`alg2RepCensored`)
  and discrete lost-sale (`alg2RepLostSale`) realizations assuming continuous marginal CDFs
  `Continuous (cdf (G t))`, epoch bounds (Lemma 10.2), and general and PL-regime
  regret upper bounds (Theorems 4.1 and 4.2)
  (Section 4), the general stochastic optimization framework and PL-condition upper bounds
  (Sections 5.1–5.2), and the analytical verifications in Section 5.3 and Appendices A–B:
  first-price auctions (Lemma 11.6), quadratic newsvendor and linear newsvendor
  (Lemma 11.4), and single-period analytical supply-uncertainty properties
  (Section 5.3.2, Appendix B.2: random-yield strong convexity, PL inequality,
  boundedness, and empirical minimizer; random-capacity transformed strong convexity on full
  `[0, xBar]`, explicit gradient under `Continuous (cdf (μ.map Z))`, PL inequality, boundedness,
  and atomic-CDF non-differentiability counterexamples). In Section 5.3.2, extending the
  algorithmic DKW/NSAA guarantees to multi-dimensional `(D_t, Z_t)` is delegated in the source
  text (`main.tex:1126`) to Remark 5.1 and is not formalized as a separate
  multi-dimensional NSAA theorem.
* **Asymptotic summaries, denominator convention & numerical experiments**: Big-O expectation
  summaries (`\tilde{\mathcal{O}}`) are formalized as explicit finite-horizon non-asymptotic bounds
  with explicit failure-event additive terms (`+ xBar * (h + b)` or `+ 2 * Cf`) at `δ = 1 / T`.
  In the PL switch-number bounds (Theorems 5.2, 3.2, and 4.2), where `T / S` is undefined at `S = 0`, the formalization uses
  `T / max S 1` so `S = 0` matches the `1`-epoch harmonic factor `1 + \ln T`. Empirical MATLAB
  simulation experiments in Section 6 and Appendix C contain no mathematical theorems and are not
  formalized.
* **Amended statements vs. formalization notes**: Several statements in `arXiv:2509.18709v1` require
  hypotheses or constant/logarithmic corrections (see `## Formalization Notes`); both the sharp
  amended theorems and formal counterexamples to the unmodified printed statements are proved in
  Lean. For Theorem 3.4 (Section 3.3 / Appendix), the base proof works on `[0, 1]` using a
  `θ`-shifted raised-cosine family for Part (1) and the smooth density `1 ± 2ε sin(2πx)`
  (`|ε| ≤ 1/4`) for Part (2), avoiding the `[0, 2]` step-density typos in the appendix sketch, and
  extends via spatial scaling to `α * xBar ≤ 1/2`.

## Module Inventory & Source Mapping

| Module | Paper Sections / Labels | Main Declarations |
| --- | --- | --- |
| [`Papers/arxiv-2509.18709.lean`](Papers/arxiv_2509_18709/) | Root export | Re-exports all 16 submodules of `Papers.arxiv_2509_18709` |
| [`Defs.lean`](Papers/arxiv_2509_18709/Defs.lean) | Sec. 2, 3, 5 (Eqs. (2)–(3), Def. 3.1, Assumptions 5.1–5.6) | `switchCount`, `tvVariation`, `empCdfInterval`, `goodEvent`, `dynamicRegret`, `newsvendorCost`, `IsGlobalMinSep`, `IsBoundedProblem`–`HasCdfLipGrad` |
| [`Partition.lean`](Papers/arxiv_2509_18709/Partition.lean) | App. A (Lemma 11.2, partition procedure, epoch/series bounds) | `IntervalPartition`, `exists_variation_partition`, `exists_switch_partition`, `refinePartitions`, `numParts_le_of_no_contained_epoch`, harmonic/sqrt/Jensen bounds |
| [`AppLemmas.lean`](Papers/arxiv_2509_18709/AppLemmas.lean) | Sec. 5.3, App. B (Lemma 11.3, Def. B.1, App. B.2) | `abs_integral_sub_le_of_lipschitz_of_cdf_sub_le`, `IsTransformedStronglyConvex`, `capTransform`, `capTransformInv`, `isTransformedStronglyConvex_capObj`, `capObj_pl_inequality`, `not_differentiableAt_capTransform_atomic`, `yieldLoss`, `strongConvexOn_yieldObj`, `hasDerivAt_yieldObj`, `yieldObj_pl_inequality` |
| [`AppVerify.lean`](Papers/arxiv_2509_18709/AppVerify.lean) | Sec. 5.3, App. B (Lemma 11.4, Sec. 5.3.2, App. B.2, Lemma 11.6) | `auctionLoss`, `quadLoss`, `linLoss` verifications (`IsBoundedProblem`–`HasCdfLipGrad`), `not_quadGrad_cdfLip_xBar_sq`, `not_exists_empGradInterval_newsvendorSubgrad_le`, `not_exists_gradOptOracle_newsvendorSubgrad`, `linGradEmpOracle`, `capLoss`, `capObj_bounded`, `yieldObj_bounded`, `hasGradientAt_capObj`, `capObj_pl_inequality_explicit`, `yieldEmpMinimizer`, `not_hasGradientAt_capObj_atomic` |
| [`LowerBoundGeneral.lean`](Papers/arxiv_2509_18709/LowerBoundGeneral.lean) | Sec. 3.3, App. (Theorem 3.3) | `CausalPolicy`, `RandCausalPolicy`, `IsContinuousInstanceS`, `IsContinuousInstanceV`, `lbTwoModeMeasure`, `thm_lb_cxv_switch*`, `thm_lb_cxv_tv*` |
| [`LowerBoundStrongBase.lean`](Papers/arxiv_2509_18709/LowerBoundStrongBase.lean) | Sec. 3.3 (Theorem 3.4, Part 2 base) | `IsMinSepInstanceS`, `IsMinSepInstanceV`, `[0, 1]` density/calculus helpers, `lbSinMeasure`, `sin_batch_minimax_avg_lower_bound` |
| [`LowerBoundStrong.lean`](Papers/arxiv_2509_18709/LowerBoundStrong.lean) | Sec. 3.3, App. (Theorem 3.4) | `lbProfile`, `lbCosMeasure`, `lbCosPriorMeasure`, `vanTrees_cos_batch_lower_bound`, `thm_lb_str_switch*`, `thm_lb_str_tv*` |
| [`LowerBoundErrata.lean`](Papers/arxiv_2509_18709/LowerBoundErrata.lean) | Sec. 3.3 (Theorems 3.3–3.4 scaling & formalization notes) | `scaleMeasure`, `thm_lb_str_switch_scaled*`, `thm_lb_str_tv_scaled*`, `cdf_eq_uniform_of_alpha_mul_xBar_eq_one`, `minimax_regret_eq_zero_of_alpha_mul_xBar_eq_one`, `not_thm_lb_cxv_*`, `not_thm_lb_str_*` |
| [`GeneralOpt.lean`](Papers/arxiv_2509_18709/GeneralOpt.lean) | Sec. 5.1, App. (Lemma 10.1, Alg. 3, Lemma 11.1, Theorem 5.1) | `goodEvent_measureReal_ge`, `nsaaEpochStart`, `nsaaDecision`, `nsaaEpochPartition_numParts_le_*`, `thm_general_ub`, `expected_regret_general_ub` |
| [`GeneralPL.lean`](Papers/arxiv_2509_18709/GeneralPL.lean) | Sec. 5.2, App. (Theorem 5.2) | `thm_pl_ub_switch`, `thm_pl_ub_tv`, `thm_pl_ub`, `expected_regret_pl_ub`, `not_thm_pl_ub_switch_single_Cf`, `not_thm_pl_ub_tv_sqrt_log` |
| [`Newsvendor.lean`](Papers/arxiv_2509_18709/Newsvendor.lean) | Sec. 3.1–3.2 (Alg. 1, Theorems 3.1–3.2) | `saaNewsvendorOracle`, `nsaaNewsvendorDecision`, `measure_compl_mem_Ioo_and_pairwise_ne_eq_zero`, `thm_uncensored_nvp_ub_general`, `thm_uncensored_nvp_ub_pl`, `not_thm_uncensored_nvp_ub_pl_tv_sqrt_log` |
| [`CensoredBase.lean`](Papers/arxiv_2509_18709/CensoredBase.lean) | Sec. 4 (Alg. 2, simulators & discrete witnesses) | `censoredInd_*`, `sim*`, `lostSale*`, `alg2RawCensoredState`, `alg2RawCensoredDecision`, `not_alg2Raw_censored_discrete_zero*`, `not_alg2RawCensored_discrete_zero*` |
| [`CensoredWitness.lean`](Papers/arxiv_2509_18709/CensoredWitness.lean) | Sec. 4 (Alg. 2, continuous `IsGlobalMinSep` witnesses) | `witnessBMeasure`, `measure_exists_eq_sSup_alg2ActiveSet_zero_eq_zero`, `not_alg2Raw_censored_continuous_minSep` (`alg2RawDecision`), `not_alg2RawCensored_continuous_minSep` (`alg2RawCensoredDecision`) |
| [`CensoredAlg.lean`](Papers/arxiv_2509_18709/CensoredAlg.lean) | Sec. 4, App. (Lemma 10.2, repaired Alg. 2) | `alg2RepCensoredDecision`, `alg2RepLostSaleDecision`, `alg2RepCensored_ae_eq_alg2Rep`, `alg2RepCensored_numParts_le_*`, `alg2RepLostSale_numParts_le_*`, `not_alg2Rep_discrete_zero` |
| [`CensoredGeneral.lean`](Papers/arxiv_2509_18709/CensoredGeneral.lean) | Sec. 4, App. (Theorem 4.1) | `thm_censored_nvp_ub_general`, `expected_regret_censored_nvp_ub_general`, `thm_censored_nvp_ub_general_lostSale`, `expected_regret_censored_nvp_ub_general_lostSale` |
| [`Censored.lean`](Papers/arxiv_2509_18709/Censored.lean) | Sec. 4, App. (Theorem 4.2) | `thm_censored_nvp_ub_pl`, `expected_regret_censored_nvp_ub_pl`, `thm_censored_nvp_ub_pl_lostSale`, `expected_regret_censored_nvp_ub_pl_lostSale`, `not_thm_censored_nvp_ub_pl_sqrt_log`, `not_thm_censored_nvp_ub_pl_sqrt_log_printed` |
