# Formalization of `arXiv:2505.14713v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Dionissios T. Hristopulos, Anastassia Baxevani, and Giorgio Kaniadakis,
> *Stochastic Processes with Modified Lognormal Distribution Featuring Flexible Upper Tail*,
> [`arXiv:2505.14713v1`](https://arxiv.org/abs/2505.14713) (2025).

Every declaration in `Papers.arxiv_2505_14713` is verified in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms and zero `sorry`s.

**Scope & Discrepancies**: All compiled definitions, constructions, lemmas, propositions, theorems, and corollaries of `arXiv:2505.14713v1` (Sections 2–6, Appendices A–D, and Supplements S1–S2, S4) are formalized in `Papers/arxiv_2505_14713/`. Several literal claims in the preprint—most notably the infinite power-series moment identity of Theorem 4 (Eq. (31a)), the joint NLL formula Eq. (54), two entries of the Appendix D Hessian (Eqs. (88)–(89)), the large-order moment scaling remark (`On moment scaling`), and parts of the mode classification (`Theorem 1` `L724`, items 2–3, and Appendix A)—do not hold as stated; each has a counterexample formalized in Lean under standard Lean axioms and repaired wherever a sharp mathematical statement holds (see [Formalization Notes](#formalization-notes)). In Section 3.3 (`L821–827`), `MomentBounds.lean` verifies both the `μ ≥ 0` ordering and the `μ < 0` boundary reversal explicitly caveated by the authors, and generalizes Theorem 3 (`L832`) from `μ > 0` to all `μ : ℝ`. Empirical dataset studies, plots, and MATLAB/Monte-Carlo numerical tables (Sections 6.2, S3, and numerical benchmark tables) contain numerical evaluations rather than formal mathematical claims.

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing
Dionissios T. Hristopulos, Anastassia Baxevani, and Giorgio Kaniadakis,
*Stochastic Processes with Modified Lognormal Distribution Featuring Flexible Upper Tail*,
`arXiv:2505.14713v1` (`Main_and_Supplement_IEEE_arxiv.tex`),
together with the corresponding Lean 4 counterexample/disproof theorems and adjusted formulations in
`namespace Papers.arxiv_2505_14713` (all proved under standard Lean axioms: `propext`,
`Classical.choice`, `Quot.sound`).

---

### Summary Table

| # | Source Reference (`Main_and_Supplement_IEEE_arxiv.tex`, `arXiv:2505.14713v1`) | Lean Disproof / Witness | Repair / Notes |
|:--- |:--- |:--- |:--- |
| 1 | Proposition 2(i) (L468, L474) | `not_strict_deriv_kappaLog_forall_pos`, `deriv_kappaLog_one_eq_deriv_log` | `deriv_log_le_deriv_kappaLog` (all `x > 0`), `deriv_log_lt_deriv_kappaLog` (`κ ≠ 0, x ≠ 1`) |
| 2 | Appendix A, Lemma 3(ii) (L1837) | `lemma_signs_fder_part2_counterexample` | `deriv_kappaLogNormalPDFReal_inflection`, `deriv_kappaLogNormalPDFReal_inflection_sign_iff` |
| 3 | Appendix A, item 5 (L1872) | `appendix_a_item5_counterexample` | `deriv_kappaLogNormalPDFReal_inflection_eq_zero_of_median_eq` (boundary mode at `x_+ = μ_{0.5}`) |
| 4 | Theorem 1, item 2 (L735) | `theorem1_item2_counterexample` | `bimodal_of_three_distinct_pos_roots_charPoly` (requires three distinct positive roots) |
| 5 | Theorem 1, item 3 converse (L737–738) | `theorem1_item3_converse_counterexample` | Forward implication proved in `unimodal_of_at_most_one_charCoeff_nonzero`; `μ = 0` converse does not hold |
| 6 | Theorem 1 (`L724`) "up to three modes" (`L740–741`, `L757–760`, Table 2 `L1965–1966`) | `not_exists_three_localMax_kappaLogNormalPDFReal`, `card_localMax_kappaLogNormalPDFReal_Ioi_le_two`, `charPoly_pos_roots_card_le_three` | `charPoly_pos_roots_card_bounds` (`1 ≤ R ≤ 3` unconditionally; at most 2 local maxima on `(0, ∞)`, settling `R = 5` from `L740–741, L757–760`) |
| 7 | Remark `On moment scaling` (L794–796) | `not_tendsto_kappaLogNormalMoment_div_logNormal_one`, `kappaLogNormalMoment_div_logNormal_tendsto_zero` | Exact ratio tends to `0` (hence not `1`) as `ℓ → ∞` for every `κ ≠ 0, σ ≠ 0` |
| 8 | Theorem 4, Eq. (31a) (L977–996) | `not_summable_momentSeriesTerm`, `not_hasSum_momentSeriesTerm_one_zero_one`, `one_lt_kappaLogNormalMoment_one_zero_one`, `not_theorem_power_series_moments`, `momentSeries_counterexample_witness` | Diverges for general `κ > 0, σ > 0`; repaired at `σ = 0`, `κ = 0`, `κ = 1/2, ℓ = 1, μ = 0`, and via finite-order Taylor remainders |
| 9 | Joint NLL Eq. (54) (L1374–1378) | `jointNLL_eq47_counterexample`, `not_jointNLL_eq47_universal` | `kappaLogNormalJointNLL_corrMatrix`, `kappaLogNormalJointNLL_eq_neg_log_jointPDFReal` (`jointNLL_nonvacuity`) |
| 10 | Appendix D Hessian, Eqs. (88)–(89) (L2231, L2244) | `hessian_H11_counterexample`, `not_hessian_H11_eq_literal`, `hessian_eq80_counterexample`, `not_hessian_eq80_eq_literal` | `kappaLogNormalNLLHessian_eq_second_derivs` (`appendixD_nonvacuity`) |

---

### Detailed Notes

### 1. Proposition 2(i): Strict Inequality Fails at `x = 1`
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:468, 474` (Proposition 2, `arXiv:2505.14713v1`).
- **Note**: Part (i) states $\partial \ln_\kappa(x)/\partial x > \mathrm{d}\ln(x)/\mathrm{d}x$ for all $x > 0$ (and writes $(z - 1)^2 > 0$ for all $z > 0$). At $x = 1$ (so $z = x^\kappa = 1$), both derivatives equal $1$, and for $\kappa = 0$ equality holds everywhere on $(0, \infty)$.
- **Formalization**: `DeformedFunctions.lean` refutes the universal strict claim (`deriv_kappaLog_one_eq_deriv_log`, `not_strict_deriv_kappaLog_forall_pos`), proves the non-strict bound `deriv_log_le_deriv_kappaLog` for all $\kappa \in \mathbb{R}$ and $x > 0$, and establishes strict inequality `deriv_log_lt_deriv_kappaLog` under $\kappa \neq 0$ and $x \neq 1$.

### 2. Appendix A, Lemma 3(ii): Typo at Inflection Point `x_+`
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:1837` (Appendix A, Lemma 3, `arXiv:2505.14713v1`).
- **Note**: Part (ii) writes $f'_X(x_+) = f'_2(x_+) f_1(x_+)$ (omitting the positive factor $c = (\sqrt{2\pi}\sigma)^{-1}$ and using $f'_2(x_+) f_1(x_+)$ instead of $c\, f'_1(x_+) f_2(x_+)$). Because $f'_2(x_+) = 0$, the literal right-hand side vanishes identically even when $f'_X(x_+) \neq 0$.
- **Formalization**: `PdfModesSetup.lean` gives the explicit counterexample at $(\mu, \sigma, \kappa) = (0, 1, 2)$ in `lemma_signs_fder_part2_counterexample`, proves the corrected formula `deriv_kappaLogNormalPDFReal_inflection`, and verifies the resulting sign equivalence in `deriv_kappaLogNormalPDFReal_inflection_sign_iff`.

### 3. Appendix A, Item 5: Degenerate Case `μ_{0.5} = x_+`
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:1872` (Appendix A, `arXiv:2505.14713v1`).
- **Note**: Item 5 asserts that in the degenerate case $\mu_{0.5} = x_+$ there is a critical point inside the open interval $(0, \mu_{0.5})$. When $\mu_{0.5} = x_+$, however, $f'_1(x) f_2(x) > 0$ on $(0, x_+)$ and $f'_2(x)$ can be smaller in magnitude so $f'_X(x) > 0$ on all of $(0, \mu_{0.5})$, making $x_+ = \mu_{0.5}$ itself the unique mode.
- **Formalization**: `ModeClassification.lean` refutes the claim at $(\mu, \sigma, \kappa) = (9/20, 1/10, 5/3)$ (`Papers.arxiv_2505_14713.appendix_a_item5_counterexample`), where $p_1(z) = (z - 2) Q(z)$ with $Q > 0$ on $(0, \infty)$, $f'_X(x) > 0$ on $(0, \mu_{0.5})$, and $x_+ = \mu_{0.5} = 2^{3/5}$ is the unique global maximum.

### 4. Theorem 1 Item 2: Multiplicity-Counted `R = 3` Does Not Imply Bimodality
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:731, 735` (Theorem 1, `arXiv:2505.14713v1`).
- **Note**: Appendix A counts roots of $p_1(z)$ with multiplicity (`L1927`), so $R = 3$ can occur with a double positive root and only two distinct positive roots, giving an inflection point rather than a local minimum and leaving $f_X$ unimodal.
- **Formalization**: `ModeClassification.lean` exhibits $(\mu, \sigma, \kappa) = (1, 1, 1)$ (`Papers.arxiv_2505_14713.theorem1_item2_counterexample`), where $p_1(z) = (z - 1)^2 (z^4 - 4z - 1)$ has multiplicity-counted positive root count $R = 3$ yet only two distinct positive roots ($1$ and $z_2 \in (1, 2)$), and $f_X$ is unimodal with unique global mode $z_2$. The theorem is repaired for three *distinct* positive roots in `bimodal_of_three_distinct_pos_roots_charPoly`.

### 5. Theorem 1 Item 3: Converse Under `μ = 0`
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:737-738` (Theorem 1, `arXiv:2505.14713v1`).
- **Note**: Item 3 asserts that the converse ($R = 1$ implies at most one of $a, b, c$ is nonzero) holds when one of $\mu = 0$, $\kappa = 0$, $\sigma^2 = \frac{1}{4\kappa(\kappa-1)}$, or $\sigma^2 = \frac{1}{4\kappa(\kappa+1)}$ is satisfied. At $\mu = 0$ ($a = 0$), both $b$ and $c$ can be positive, which yields Descartes sign-variation count $1$ and hence $R = 1$.
- **Formalization**: `ModeClassification.lean` refutes the $\mu = 0$ converse at $(\mu, \sigma, \kappa) = (0, 1, 1)$ (`Papers.arxiv_2505_14713.theorem1_item3_converse_counterexample`), where $\mu = 0$, $b = 1 \neq 0$, $c = 7 \neq 0$, and $R = 1$ (unimodal).

### 6. Theorem 1 (`L724`): At Most Two Modes (Settling `R = 5` in `L740–741, L757–760`)
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:724` (literal claim admitting a counterexample); `740-741, 757-760, 1965-1966` (Theorem 1, Descartes `R = 5` observations, `arXiv:2505.14713v1`).
- **Note**: The opening sentence of Theorem 1 (`L724`) states *"For $\kappa > 0$ the PDF can sustain up to three modes."* In reality, three distinct positive local maxima would force two intervening positive local minima and thus five distinct positive roots of $p_1(z)$ (`R ≥ 5`). Theorem 1 item 4 (`L740–741`) and Remark `Number of Modes` (`L757–760`) accurately note that Descartes' rule of signs leaves $R = 5$ unexcluded when $a, b, c > 0$ (listing `1, 3, 5` in Table 2 Rows 26–27) and report that numerical search found no 5-root examples.
- **Formalization**: `ModeCharPoly.lean` proves unconditionally for all $\mu \in \mathbb{R}$, $\sigma > 0$, $\kappa > 0$ that $1 \le R \le 3$ (`charPoly_pos_roots_card_le_three`, `Papers.arxiv_2505_14713.charPoly_pos_roots_card_bounds`), using Rolle's theorem on $(z^6 + b z^4 + c z^2 - 1) / (z(z^2 + 1)^2) = a$ and Descartes' rule on the degree-2 numerator polynomial in $z^2$. Consequently, $f_X$ admits at most two positive local maxima (`Papers.arxiv_2505_14713.not_exists_three_localMax_kappaLogNormalPDFReal`, `Papers.arxiv_2505_14713.card_localMax_kappaLogNormalPDFReal_Ioi_le_two`), giving a counterexample to `L724` and settling the open `R = 5` question from `L740–741` and `L757–760`. No subsequent results in `arXiv:2505.14713v1` rely on Theorem 1 (`L724` / items 2–3) or Appendix A item 5 (all subsequent results are formalized in full).

### 7. Remark `On moment scaling`: Large-Order Moment Ratio Against Lognormal
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:794-796` (Section 3.2, `arXiv:2505.14713v1`).
- **Note**: The remark infers from $m_{X;\ell}(\kappa; \mu, \sigma) = m_{X;1}(\kappa/\ell; \ell\mu, \ell\sigma)$ that for $\ell \gg 1$ (so $\kappa/\ell \to 0$) the $\kappa$-lognormal moment $m_{X;\ell}(\kappa; \mu, \sigma)$ is essentially equal to the lognormal moment $m_{X;\ell}(0; \mu, \sigma) = \exp(\ell\mu + \ell^2\sigma^2/2)$. In fact, the $\exp(\ell^2\sigma^2/2)$ growth of the lognormal moment dominates the exponential-plus-power upper bound on $\exp_\kappa(y)^\ell$ whenever $\kappa \neq 0, \sigma \neq 0$.
- **Formalization**: `MomentBounds.lean` proves `Papers.arxiv_2505_14713.kappaLogNormalMoment_div_logNormal_tendsto_zero` (for every $\mu \in \mathbb{R}$, $\sigma \neq 0$, and $\kappa \neq 0$, $m_{X;\ell}(\kappa; \mu, \sigma) / m_{X;\ell}(0; \mu, \sigma) \to 0$ as $\ell \to \infty$) and its explicit negation `Papers.arxiv_2505_14713.not_tendsto_kappaLogNormalMoment_div_logNormal_one`. No subsequent results in `arXiv:2505.14713v1` rely on Remark `On moment scaling` (all subsequent results are formalized in full).

*(Formalization note for Section 3.3: `L821–827` explicitly caveats that the $\kappa$-ordering reverses when $f_Y$ has non-negligible mass on $y < 0$; `MomentBounds.lean` confirms both regimes — strict anti-monotonicity for $\mu \ge 0$ and $\mu < 0$ reversal — and generalizes Theorem 3 `L832` from $\mu > 0$ to all $\mu \in \mathbb{R}$.)*

### 8. Theorem 4 (Eq. (31a)): Divergence of the Infinite Moment Series
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:977-996` and Appendix C `L2158-2212` (`arXiv:2505.14713v1`).
- **Note**: Theorem 4 states the infinite series identity Eq. (31a) for all $\mu \ge 0, \sigma \ge 0, \kappa \ge 0$ and $\ell \in \mathbb{N}$ ($\ell > 0$ per Section 2.1, `L279`) by interchanging expectation and infinite Taylor series around $\mu$. For $\kappa > 0$, $Q(y; \kappa, \ell) = \exp_{\kappa/\ell}(\ell y)$ has complex branch points at $\mu \pm i/\kappa$ giving a finite radius of convergence $\sqrt{\mu^2 + 1/\kappa^2}$, whereas the Gaussian distribution is supported on all of $\mathbb{R}$; the resulting power-series terms grow factorially in $q$ and diverge for general $\kappa > 0, \sigma > 0$.
- **Formalization**: `MomentSeries.lean` proves under standard Lean axioms:
  - **Counterexample under all standing hypotheses**: `Papers.arxiv_2505_14713.not_summable_momentSeriesTerm` (at $(\kappa, \ell, \mu) = (1, 1, 0)$, the series fails `Summable` for every $\sigma > 0$), `Papers.arxiv_2505_14713.not_hasSum_momentSeriesTerm_one_zero_one` ($\forall s \in \mathbb{R}$, the series has no `HasSum` limit $s$), `Papers.arxiv_2505_14713.one_lt_kappaLogNormalMoment_one_zero_one` ($1 < m_{X;1}(1; 0, 1)$), `Papers.arxiv_2505_14713.not_theorem_power_series_moments` (including `0 < ℓ`), and the standing-hypothesis non-vacuity witness `Papers.arxiv_2505_14713.momentSeries_counterexample_witness`.
  - **Downstream impact**: None (all subsequent theorems and corollaries in `arXiv:2505.14713v1` are independent of Eq. (31a) and formalized in full).
  - **Valid components & adjusted formulations**: exact ODE recurrence Eq. (31b) (`momentSeriesG_succ`), explicit `g_1..g_4` Eqs. (32a–d), `Q^{(n)}` Eq. (84) (`iteratedDeriv_kappaExp_div_mul`), Wick–Isserlis moments Eq. (83), convergent `κ = 0` Eqs. (33a–b) (`hasSum_momentSeriesTerm_zero_param`, `kappaLogNormalMoment_zero_param_eq_momentSeriesRHS`), exact `σ = 0` (`kappaLogNormalMoment_zero_sd_eq_momentSeriesRHS`), exact terminating polynomial case `(κ, ℓ, μ) = (1/2, 1, 0)` (`kappaLogNormalMoment_half_one_zero_eq_momentSeriesRHS`), and finite-order truncated Taylor remainder identities and bounds (`kappaLogNormalMoment_eq_taylor_add_remainder`, `kappaExp_div_mul_taylor_remainder_bound_Icc`, `kappaExp_div_mul_taylor_remainder_bound_ball`).

### 9. Joint NLL Eq. (54): Missing `N ln 2` and `σ^{2N}` Exponent in Mahalanobis Term
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:1374-1378` (Eq. (54), `arXiv:2505.14713v1`).
- **Note**: Substituting $\mathbf{C}_Y = \sigma^2 \boldsymbol{\rho}$ into the multivariate normal term $-\ln f_{\mathbf{Y}}(\ln_\kappa(\mathbf{x})) - \ln |\det \mathbb{J}|$ yields $\frac{1}{2}\ln(\sigma^{2N}\det\boldsymbol{\rho}) + \frac{1}{2\sigma^2}(\mathbf{y}_S - \mu\mathbf{1})^\top \boldsymbol{\rho}^{-1}(\mathbf{y}_S - \mu\mathbf{1}) + \frac{N}{2}\ln(2\pi) + N\ln 2 - \sum_{i=1}^N \ln(x_i^{\kappa-1} + x_i^{-\kappa-1})$. Literal Eq. (54) writes $\frac{1}{2\sigma^{2N}}$ instead of $\frac{1}{2\sigma^2}$ in the quadratic form and omits the $+ N \ln 2$ Jacobian normalization term.
- **Formalization**: `LikelihoodEstimation.lean` proves `Papers.arxiv_2505_14713.jointNLL_eq47_counterexample` and `Papers.arxiv_2505_14713.not_jointNLL_eq47_universal` (showing Eq. (54) fails even up to a $\mu$-independent additive constant at $N = 2, \sigma = 2, \kappa = 1, \boldsymbol{\rho} = I_2, \mathbf{x} = (1, 1)^\top$; helper identifiers retain `eq47` from earlier draft numbering), and proves the exact formulas `Papers.arxiv_2505_14713.kappaLogNormalJointNLL_corrMatrix` and `Papers.arxiv_2505_14713.kappaLogNormalJointNLL_eq_neg_log_jointPDFReal` (with correlated witness `Papers.arxiv_2505_14713.jointNLL_nonvacuity`). No downstream theorem depends on literal Eq. (54) (all subsequent results are formalized in full).

### 10. Appendix D Hessian Eqs. (88)–(89): `H_{1,1}` and Third Line of `H_{3,3}`
- **Source**: `Main_and_Supplement_IEEE_arxiv.tex:2231, 2244` (Appendix D, Eqs. (88)–(89), `arXiv:2505.14713v1`).
- **Note**:
  1. In the $(1, 1)$ entry (`L2231`) of Eq. (88), differentiating Eq. (53a) $\partial \mathrm{NLL}/\partial \mu = -\frac{1}{N\sigma^2}\sum_{i=1}^N (\ln_\kappa(x_i) - \mu)$ with respect to $\mu$ sums $N$ copies of $+1$, giving $\frac{1}{\sigma^2}$, whereas Eq. (88) prints $\frac{1}{N\sigma^2}$.
  2. In the third line of Eq. (89) (`L2244`) for $\partial^2 \mathrm{NLL}/\partial \kappa^2$, differentiating the Jacobian contribution $-\frac{1}{N}\sum_{i=1}^N \ln(x_i)\tanh_\kappa$ (via $(x_i^{\kappa-1} - x_i^{-\kappa-1})/(x_i^{\kappa-1} + x_i^{-\kappa-1}) = \frac{\ln_\kappa(x_i)}{s_{i;\kappa}}$) gives $-\frac{1}{N}\sum_{i=1}^N \left[\ln^2(x_i) - \ln^2(x_i)\frac{(\ln_\kappa(x_i))^2}{s_{i;\kappa}^2}\right]$ (equivalently $+\frac{1}{N}\sum_{i=1}^N [\dots]$ with the inner signs matching `L2244`), whereas literal `L2244` writes an outer minus sign together with $[-\ln^2(x_i) + \dots]$, reversing the entire Jacobian Hessian contribution.
- **Formalization**: `LikelihoodEstimation.lean` refutes both literal expressions (`Papers.arxiv_2505_14713.hessian_H11_counterexample`, `Papers.arxiv_2505_14713.not_hessian_H11_eq_literal`, `Papers.arxiv_2505_14713.hessian_eq80_counterexample`, `Papers.arxiv_2505_14713.not_hessian_eq80_eq_literal`, where identifiers retain `eq80` from earlier draft numbering) and proves that all nine entries of `kappaLogNormalNLLHessian` equal the iterated second partial derivatives of `kappaLogNormalMarginalNLL` (`Papers.arxiv_2505_14713.kappaLogNormalNLLHessian_eq_second_derivs`, with non-vacuity witness `Papers.arxiv_2505_14713.appendixD_nonvacuity`). No downstream theorem depends on the literal typographical slips in Eqs. (88)–(89) (all subsequent results are formalized in full).

## Source & Attribution

- **Title**: *Stochastic Processes with Modified Lognormal Distribution Featuring Flexible Upper Tail*
- **Author(s)**: Dionissios T. Hristopulos, Anastassia Baxevani, Giorgio Kaniadakis
- **Copyright**: Copyright © 2025 Dionissios T. Hristopulos, Anastassia Baxevani, Giorgio Kaniadakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14713 (`arXiv:2505.14713v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Supporting Library Modules (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| [KaniadakisDeformation.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/KaniadakisDeformation.lean) | `Real.kappaExp`, `Real.kappaLog`, hyperbolic identities, order-isomorphism, $C^\infty$ calculus, Taylor polynomials `Real.kappaExpPoly`, and `HasSum` series |
| [GaussianHalfMoment.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Hypergeometric/GaussianHalfMoment.lean) | Gradshteyn–Ryzhik half-line Kummer `Real.kummerM` moment integrals and negative half-line `erfc` tilted integrals |

### Paper Modules (`Papers/arxiv_2505_14713/`, `namespace Papers.arxiv_2505_14713`)

| Module | Paper Coverage | Main Topics |
|:--- |:--- |:--- |
| [arxiv_2505_14713.lean](Papers/arxiv_2505_14713/) | Root umbrella | Exports all 14 paper modules |
| [Defs.lean](Papers/arxiv_2505_14713/Defs.lean) | §§2.3, 3.1, 3.3, 3.6, 4, 5 | `IsLognormalProcess`, `kappaLogNormalMeasure`, `IsKappaLogNormalRV`, PDF/CDF/median/quantile/hazard/moment, `IsKappaLogNormalProcess`, joint PDF, marginal NLL |
| [DeformedFunctions.lean](Papers/arxiv_2505_14713/DeformedFunctions.lean) | §2.2, §S1 | Asymptotics, convexity, Propositions 1–3 (+ Proposition 2(i) `x = 1` formalization note), Proposition S1, integral & `sinh` representations |
| [MarginalFunctions.lean](Papers/arxiv_2505_14713/MarginalFunctions.lean) | §§2.3, 3.1 | Lognormal process review (Eqs. (15)–(20)), `κ`-lognormal `HasPDF`, `pdf`, closed-form CDF (Eq. (24)), quantile inversion (Eq. (25)) |
| [TailAndLognormalHazard.lean](Papers/arxiv_2505_14713/TailAndLognormalHazard.lean) | Remark 1, §§3.5, 3.6, S2 | Exact `κ = 1` right-tail ratio, extreme-value quantile ratios (Eqs. (34)–(35), (97a)–(97b)), lognormal hazard asymptotics (Eqs. (36)–(38)) |
| [KappaHazardAndScaling.lean](Papers/arxiv_2505_14713/KappaHazardAndScaling.lean) | §§3.6–3.7 | `κ`-lognormal hazard rate (Eqs. (39)–(40)), `h_κ(0) = 0`, `κ = 1/2` asymptotics trichotomy, failure of exact scaling invariance (`κ > 0`) |
| [PdfModesSetup.lean](Papers/arxiv_2505_14713/PdfModesSetup.lean) | Theorem 1, Appendix A | Factorization `f_X = c f_1 f_2` (Eqs. (61)–(62)), inflection `x_+` (Eq. (63)), Lemmas 1–3 (+ Lemma 3(ii) formalization note), global mode existence, localization intervals |
| [ModeCharPoly.lean](Papers/arxiv_2505_14713/ModeCharPoly.lean) | Theorem 1 (Eq. (26)), Appendix A | Characteristic polynomial `p_1(z)`, Eq. (64) sign equivalences, Rolle/Descartes proof of `1 ≤ R ≤ 3` & `≤ 2` modes (refuting `L724` and settling `R = 5`) |
| [ModeClassification.lean](Papers/arxiv_2505_14713/ModeClassification.lean) | Theorem 1 (1–4), Table 2, Appendix A | Unimodality (`R = 1`), repaired bimodality (3 distinct roots), Table 2 feasibility & `signVariations`, formalization notes counterexamples & regime witnesses |
| [MomentBounds.lean](Papers/arxiv_2505_14713/MomentBounds.lean) | Theorems 2–3, Appendices B–C | Moment scaling (Eq. (28)), `κ/ℓ → 0` remark refutation, `μ ≥ 0` ordering & `μ < 0` reversal, Kummer `1F1` lower/upper bounds (Eqs. (29)–(30), generalized to `μ : ℝ`) |
| [MomentSeries.lean](Papers/arxiv_2505_14713/MomentSeries.lean) | Theorem 4, Appendix C | Recurrence Eq. (31b), Eqs. (32a–d), `Q^{(n)}` (Eq. (84)), Wick–Isserlis (Eq. (83)), `κ = 0` `HasSum` (Eqs. (33a–b)), refutation of Eq. (31a), & repairs |
| [LikelihoodEstimation.lean](Papers/arxiv_2505_14713/LikelihoodEstimation.lean) | §§5.1–5.2, Appendix D | Marginal NLL gradient (Eqs. (53a–c)), stationary point at `κ = 0`, joint NLL via `mvnNegLogLik` (+ Eq. (54) refutation), Appendix D `3 × 3` Hessian (+ `H_{1,1}` & Eq. (89) refutations) |
| [QuantileFitAndSpatialKernels.lean](Papers/arxiv_2505_14713/QuantileFitAndSpatialKernels.lean) | §§6.1, 6.3, 6.4, S4 | Synthetic sampling, quantile estimators (Eq. (55)) & `u(κ)` (Eq. (56)), MVN `CFC.sqrt` simulation, anisotropic exponential (Eqs. (58a–b)) & Matérn (Eq. (98), `ν = 1/2, 3/2`) spatial kernels |
| [LdhoKernel.lean](Papers/arxiv_2505_14713/LdhoKernel.lean) | §6.3 (Eq. (57)) | LDHO covariance kernel, closed-form Fourier transform, Fourier-inversion spectral measure, strict positive definiteness, & MVN realization |
| [StochasticProcess.lean](Papers/arxiv_2505_14713/StochasticProcess.lean) | §4 (κ-lognormal stochastic process, Theorem 5, Eq. (45), warped GPR) | Process finite-dim laws (Eqs. (41)–(42)), Jacobi multivariate density theorem (Eqs. (43)–(44b)), joint PDF (Eq. (45)), latent/observation GPR conditioning (Eqs. (46)–(48)), quantile invariance & prediction interval (Eq. (49)), mode bound (Eq. (50)), & 2-site witness |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_14713
lake exe axioms --module Papers.arxiv_2505_14713
```
