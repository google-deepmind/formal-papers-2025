# Formalization of *Generalization Guarantees for Representation Learning via Data-Dependent Gaussian Mixture Priors* (`arXiv:2502.15540v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified while formalizing compiled LaTeX claims from Milad
Sefidgaran, Abdellatif Zaidi, and Piotr Krasnowski, *Generalization Guarantees for Representation
Learning via Data-Dependent Gaussian Mixture Priors* (`arXiv:2502.15540v2`, `main.tex`).
In each case, an explicit counterexample on genuine continuous-feature or Gaussian-mixture spaces
and a sharp amended theorem are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Bit-to-Nat Conversion Factor $2 / \ln 2$ in Theorems 1–2, Appendix A, and Propositions 1–2

- **Source locations**: `main.tex:166-176` (Theorem 1, Eq. (9)), `main.tex:242-251` (Theorem 2, Eq. (13)), `main.tex:559-581` (Appendix A), `main.tex:626-635` (Appendix B.1, Proposition 1), `main.tex:650-656` (Appendix B.2, Proposition 2), and proof steps at `main.tex:1099-1107, 1184-1186, 1212-1226, 1277-1287, 1303-1329`.
- **Note**: The binary Shannon entropy $h_b(x) = -x\log_2 x - (1-x)\log_2(1-x)$ and binary Jensen–Shannon divergence $h_D(x_1, x_2) = 2h_b((x_1+x_2)/2) - h_b(x_1) - h_b(x_2) \in [0, 2]$ are defined in base-$2$ bits (`main.tex:143-148`), whereas the Kullback–Leibler divergence $D_{\mathrm{KL}}(P\|Q) = \mathbb{E}_P[\ln(P/Q)]$ and $\log$ in Donsker–Varadhan's inequality use natural logarithms (`main.tex:79, 1099-1102, 1214`). Because $\mathbb{E}[\exp(\frac{n \ln 2}{2} h_D)] \le n$ holds in nats (`bernoulli_mgf_hD_le_n` in `EntropyBounds.lean`), applying Donsker–Varadhan to $\frac{n \ln 2}{2} f$ introduces the conversion factor $2 / \ln 2 \approx 2.885$ multiplying $(\mathrm{MDL}(\mathbf{Q}) + \ln n) / n$, $(D_{\mathrm{KL}} + \ln(n/\delta))/n$, the differential-privacy max-information penalty, and the partial-symmetry log term. (Additionally, in Proposition 2, $\exp(\frac{n \ln 2}{2} \cdot 2) = 2^n$, tightening $\delta e^{2n} + n e^\varepsilon$ to $\delta 2^n + n e^\varepsilon$.)
- **Refutations (unscaled bounds at $n = 10$ on $X = \mathbb{R}$, $U = \mathbb{R}$, $C = 2$)**:
  - Theorem 1: `Papers.arxiv_2502_15540.unscaled_generalization_exp_hD_false_at_ten` (`LossyGeneralizationBounds.lean`).
  - Theorem 2 (at $\delta = 1/2$): `Papers.arxiv_2502_15540.unscaled_generalization_tail_hD_false_at_ten` (`LossyGeneralizationBounds.lean`).
  - Proposition 1 (at $\delta = 1/2$, $\varepsilon_p = 0$): `Papers.arxiv_2502_15540.counterexample_unscaled_dp_prior_tail_bound` (`PartiallySymmetricPriors.lean`).
  - Proposition 2 (at $\varepsilon = (\ln 2)/2$, $\delta = 0$): `Papers.arxiv_2502_15540.counterexample_unscaled_partially_symmetric_exp_bound` (`PartiallySymmetricPriors.lean`).
- **Amended bounds**: Proved with the exact $2 / \ln 2$ factor for all $n \ge 3$ (and specialized to $n \ge 10$) in `generalization_exp_hD` and `generalization_tail_hD` (`GeneralizationBounds.lean`), `lossy_generalization_hDInv` and `lossy_generalization_sqrt_hD` (`LossyGeneralizationBounds.lean`), `dp_prior_tail_bound` and `dp_prior_tail_bound_sharp` (`NonSymmetricPriors.lean`), and `partially_symmetric_exp_bound_sharp` / `partially_symmetric_exp_bound` (`PartiallySymmetricPriors.lean`).

### 2. Raw Variance Stationarity vs. Constant-Normalizer EM Surrogate in Lossless $D_{\mathrm{est}}$

- **Source locations**: `main.tex:741-752` (Appendix C.2, lossless single-view optimal updates).
- **Note**: The lossless optimal variance update in Appendix C.2 presents ${\sigma^{*}_{c,m,j}}^2 = \frac{1}{b_{c,m}} \sum_{i\in[b]} (\gamma_{i,c,m} \sigma_{x_i,j}^2 + 2\tilde{\gamma}_{i,c,m}(\mu_{x_i,j} - \mu_{c,m,j}^{(t)})^2)$ as solving $\partial D_{\mathrm{est}} / \partial \sigma_{c,m,j} = 0$ for raw $D_{\mathrm{est}} = (D_{\mathrm{var}} + D_{\mathrm{prod}})/2$. Because the Gaussian normalizing prefactor $(\prod_j 2\pi \sigma_{y_i,m,j}^2)^{-1/2}$ of $t'_{i,m}$ (from the Gaussian product integral) also depends on $\sigma_{c,m,j}$, raw $D_{\mathrm{est}}$ is not stationary at $\sigma^*_{c,m,j}$.
- **Counterexample**: `Papers.arxiv_2502_15540.losslessDEst_raw_variance_counterexample` (`GaussianMixtureLossless.lean`) exhibits $(b, C, M, d) = (1, 1, 1, 1)$ with $\mu_{x_1} = \mu^{(t)} = 0$ and $\sigma_{x_1} = 1$, where the update gives $\sigma = 1$ (${\sigma^*}^2 = 1$), yet raw $D_{\mathrm{est}}$ has derivative $1/2 \neq 0$ at $\sigma = 1$ and attains a strictly smaller value at $\sigma = 1/\sqrt{2}$ ($\sigma^2 = 1/2$).
- **Formalization**: `losslessEstSurrogate_mStep_optimality` (`GaussianMixtureLossless.lean`) proves that this update uniquely minimizes the constant-normalizer EM surrogate majorizer `losslessEstSurrogate`, in which both $\beta_{i,c,m}$ and the normalizing prefactor in $t'_{i,m}$ are frozen at iteration $(t)$.

### 3. Lossy Gaussian Mixture Prior: Self-Attention Normalization, Independent vs. Coupled Priors, and EM Mean Stationarity

- **Source locations**: `main.tex:358-360` (Section 4.2), `main.tex:795-804` (Appendix C.3, lossy upper and variational bounds), and `main.tex:834-855` (Appendix C.3, lossy optimal updates).
- **Discrepancies**:
  1. **Weighted self-attention factors (`main.tex:358-360`)**: Relative to the lossy component KL at `main.tex:352` (with variance $\sqrt{d}/2$ for $\hat{U}_1$ and $v + \varepsilon$ for $\hat{U}_2$), `main.tex:358-360` omits the factor of $2$ in the cross-term and norm exponents (`2 ⟨μ_x, μ_{y,m}⟩ / √d` and `‖μ_{y,m}‖^2 / √d`) and omits the $+\varepsilon$ shifts in the variance log-ratio formula inside $\beta_{y_i,m}^{(t)}$. `Papers.arxiv_2502_15540.lossy_raw_attention_counterexample` refutes the un-repaired expression, and `lossyEResp_eq_weighted_attention` establishes the exact weighted self-attention softmax identity (`GaussianMixtureLossy.lean`).
  2. **Independent convolution prior vs. coupled mixture prior (`main.tex:795-803`)**: $Q_c^{\mathrm{ind}} = Q_{c,1} * Q_{c,2}$ (`lossyIndepPrior`, `main.tex:795`) satisfies `klDiv(P_Uhat || lossyIndepPrior) ≤ lossyKLUpper` (`klDiv_lossyIndepPrior_le_lossyKLUpper`), whereas the variational bound `lossyDVar` upper-bounds `klDiv(P_Uhat || lossyCoupledPrior)` (`klDiv_lossyCoupledPrior_le_lossyDVar`) for the coupled mixture $Q_c^{\mathrm{coup}} = \sum_{m=1}^M \alpha_{c,m} (Q_{c,m,1} * Q_{c,m,2})$. Conflating the two priors fails in both directions: `lossyIndepPrior_eq_var_counterexample` shows `lossyDVar < lossyKLUpper`, and `lossyCoupledPrior_eq_upper_counterexample` shows `lossyKLUpper < klDiv(P_Uhat || lossyCoupledPrior)` (`GaussianMixtureLossy.lean`).
  3. **Raw mean stationarity vs. EM surrogate (`main.tex:834-855`)**: The lossy optimal mean update in Appendix C.3 states $\mu^*_{c,m} = \frac{1}{\hat{b}_{c,m}} \sum_{i} \hat{\gamma}_{i,c,m} \mu_{x_i}$ ($\hat{\gamma} = (2\gamma + \beta)/3$) solves $\partial D_{\mathrm{est}} / \partial \mu_{c,m,j} = 0$ on raw $D_{\mathrm{est}}$. Because $\beta_{i,c,m}$ depends on $\mu_{c,m}$ via $\tilde{t}_{i,m}$, raw $D_{\mathrm{est}}$ is not stationary at $\mu^*$: `Papers.arxiv_2502_15540.lossyDEst_raw_mean_stationarity_counterexample` proves strictly negative derivative at `lossyOptMean` for $(b, C, M, d, \varepsilon) = (2, 1, 2, 1, 1)$, while `lossyEstSurrogate_mStep_optimality` proves $(\alpha^*, \mu^*, v^*)$ uniquely minimizes the EM majorizer `lossyEstSurrogate` with frozen $(\gamma, \beta)$ (`GaussianMixtureLossyEM.lean`).

### 4. Summation Index Range in Appendix F.1 GM–GM KL Estimates

- **Source locations**: `main.tex:975, 982` (Appendix F.1, product and variational GM–GM KL approximations).
- **Note**: For mixtures $P = \sum_{j=1}^N \beta_j P_j$ and $Q = \sum_{i=1}^M \alpha_i Q_i$, the numerator sum over $j'$ is written $j' \in [M]$ rather than $j' \in [N]$. In `gmKlProdApprox` and `gmKlVarApprox` (`GaussianMixtureBasics.lean`), $j'$ is indexed over `Fin N`, ensuring `gmKlApprox_self` holds identically when $P = Q$.

### 5. Gaussian-Noise Variance Non-Positivity in Stochastic EM Updates

- **Source locations**: `main.tex:331-335` (Section 4.1, Eq. (21)), `main.tex:356` (Section 4.2), `main.tex:763-767` (Appendix C.2, stochastic lossless updates), and `main.tex:857-861` (Appendix C.3, stochastic lossy updates).
- **Note**: In both lossless and lossy stochastic EM updates, component variances are updated as ${\sigma_{c,m}^{(t+1)}}^2 = (1 - \eta_2){\sigma_{c,m}^{(t)}}^2 + \eta_2{\sigma_{c,m}^*}^2 + \mathfrak{Z}_2^{(t+1)}$ with i.i.d. centered Gaussian noise $\mathfrak{Z}_2^{(t+1)} \sim \mathcal{N}(\mathbf{0}_d, \zeta_2^{(t+1)}\mathrm{I}_d)$ ($\zeta_2^{(t+1)} > 0$). Because any nondegenerate Gaussian assigns strictly positive probability to $(-\infty, a)$ (`gaussianReal_Iio_pos`), the unclamped raw update yields non-positive coordinates ($w_j \le 0$) and even $w_j + \varepsilon < 0$ (violating both $\sigma_{c,m,j}^2 > 0$ and $\sigma_{c,m,j}^2 + \varepsilon > 0$ needed for Gaussian densities and KL finiteness) with strictly positive probability.
- **Counterexamples**:
  - Distributional statements: `Papers.arxiv_2502_15540.rawStochasticVarUpdateLaw_nonpos_pos` and `rawStochasticVarUpdateLaw_lt_neg_pos` (`GaussianMixtureBasics.lean`), plus `lossless_stochastic_updates_properties`, `lossyDVar_stochastic_updates_properties`, and `lossyEst_stochastic_updates_properties`.
  - Concrete $(b, C, M, d) = (1, 1, 1, 1)$ witnesses with $\eta_2 = 1/2, \zeta_2 = 1$: `Papers.arxiv_2502_15540.lossless_raw_var_update_nonpositive_counterexample` (`GaussianMixtureLossless.lean`) and `Papers.arxiv_2502_15540.lossy_raw_var_update_lt_neg_eps_counterexample` (`GaussianMixtureLossyEM.lean`, witnessing both $w_0 \le 0$ and $w_0 + 1 < 0$ with positive probability).
- **Formalization**: `clampedVarUpdate` and `clampedStochasticVarUpdateLaw` (`GaussianMixtureBasics.lean`) apply coordinatewise positivity clamping $\max(v_{\min}, \max(0, \cdot))$ with floor $v_{\min} > 0$, agreeing identically with the unclamped Gaussian update whenever all updated coordinates are at least $v_{\min}$ (`clampedVarUpdate_coe_eq_of_le`) while guaranteeing $[v_{\min}, \infty)^d$ positivity with probability $1$ (`clampedStochasticVarUpdateLaw_prob_pos`) and almost-surely finite KL divergences (`clampedStochasticVarUpdateLaw_ae_pos_and_klDiv_ne_top`).

## Source & Attribution

- **Title**: *Generalization Guarantees for Representation Learning via Data-Dependent Gaussian Mixture Priors*
- **Author(s)**: Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski
- **Copyright**: Copyright © 2025 Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15540 (`arXiv:2502.15540v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, constructions, lemmas,
propositions, theorems, and corollaries of `arXiv:2502.15540v2` (`main.tex`
and `defs.tex`, including the encoder–decoder Markov chain setup in Figure 1 `Fig/CRL.png`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Experimental tables and
training curves (`main.tex`, Section 5 and Appendix E) are empirical reports and carry no theorem
statements.

Where compiled statements in `arXiv:2502.15540v2` contain scaling, indexing, positivity, or
stationarity discrepancies—most notably the omitted bit-to-nat factor $2 / \ln 2$ in Theorems 1–2,
Appendix A, and Propositions 1–2, the constant-normalizer EM surrogate vs. raw derivative in
lossless and lossy Gaussian mixture updates, the split between independent and coupled lossy priors,
the missing factor $2$ and $+\varepsilon$ in Section 4.2 weighted self-attention, and non-positive
variance outcomes from unbounded Gaussian noise in stochastic EM updates—this development proves
explicit continuous-feature / Gaussian-mixture counterexamples to the un-repaired expressions and
formalizes sharp amended versions in full. See `## Formalization Notes` for details.

## Module Map

### Supporting Reusable Library Modules (`PaperLib/`)

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib/InformationTheory/DifferentialPrivacy/MaxInformation.lean` | Measure-theoretic $\beta$-approximate max-information (`InformationTheory.HasApproxMaxInfo`, `approxMaxInfo`), sub-Gaussian privacy-loss concentration for pure $\varepsilon$-DP mechanisms on product distributions (Dwork et al. 2015, Thm. 20), and randomized-response witnesses. |
| `PaperLib/InformationTheory/KullbackLeibler/GaussianMixtureBounds.lean` | Empirical KL barycenter optimality (`InformationTheory.uniformMixture`, `ProbabilityTheory.uniformStdSimplex`), variational upper bound and optimal Gibbs responsibilities (`klVariationalResp`) for `finiteMixtureMeasure`, 1D/$d$-dimensional diagonal Gaussian product integrals, Durrieu–Thiran–Kelly lower bound, and bimodal mixture bounds. |

### Paper Modules (`Papers/arxiv_2502_15540/` and `Papers/arxiv_2502_15540.lean`)

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_15540/Defs.lean` | §2 (`sec:setup`), §3.1 (`def:symmetry`) | Stochastic encoder–decoder Markov kernels (`predKernel`, `latent2nKernel`), 0–1 risks (`popRisk`, `empRisk`, `genError`), `IsSymmetricPrior`, `IsStronglySymmetricPrior`, `mdlENNReal`/`mdl`, KL chain-rule reduction, and $h_b, h_D, h_C, h_D^{-1}$. |
| `Papers/arxiv_2502_15540/EntropyBounds.lean` | §3.1, App. G.1, App. G.5 (`lem:claim`) | Convexity, monotonicity, and Pinsker bounds on $h_D$, bridge to `InformationTheory.jensenShannonDiv`, properties of $h_C$ and $h_D^{-1}$, label-matching swaps, Lemma 1 (`lem_claim`), and the $\mathrm{Bern}(1/2)^{\otimes n}$ MGF bound $\le n$. |
| `Papers/arxiv_2502_15540/GeneralizationBounds.lean` | §3.1–3.2 (`th:generalizationExp_hd`, `th:generalization_tail_hd_exp`), App. G.1–G.2 | Repaired in-expectation (`generalization_exp_hD`) and tail (`generalization_tail_hD`) $h_D$ generalization bounds with factor $2/\ln 2$, realizable/unrealizable expected error corollaries, and $\sqrt{2C/n}$ expected empirical label $\ell_1$ bound (`integral_empLabelL1Dist_le`). |
| `Papers/arxiv_2502_15540/LossyGeneralizationBounds.lean` | §3.3 (`sec:lossy`), App. A (`sec:lossy_intuition`) | Quantized encoder kernel `quantizedAlg`, lossy $h_D^{-1}$, realizable, and square-root bounds (`lossy_generalization_hDInv`, `lossy_generalization_sqrt_hD`), continuous-feature Gaussian mixture non-vacuity witness (`exists_gaussian_mixture_nonvacuous`), and $n = 10$ counterexamples refuting unscaled Theorems 1–2. |
| `Papers/arxiv_2502_15540/NonSymmetricPriors.lean` | App. B.1 (`def:diff_private`, `prop:generalization_tail_hd_exp_partial`), App. G.3 (`def:max_inf`) | Measurable space of strongly symmetric priors (`StronglySymmetricPriorSpace`), seeded DP mechanisms (`IsDifferentiallyPrivatePrior`), `HasSeedMaxInfo`, and repaired tail bounds (`dp_prior_tail_bound`, `dp_prior_tail_bound_sharp`). |
| `Papers/arxiv_2502_15540/PartiallySymmetricPriors.lean` | App. B.2 (`def:partial_symmetry`, `prop:generalizationExp_hd_partial`), App. G.4 | Label-preserving permutation symmetrization (`symmetrizePrior`), `IsPartiallySymmetricPrior`, repaired in-expectation bounds (`partially_symmetric_exp_bound_sharp`, `partially_symmetric_exp_bound`), DP and non-symmetric witnesses, and $n = 10$ counterexamples refuting unscaled Propositions 1–2. |
| `Papers/arxiv_2502_15540/GaussianMixtureBasics.lean` | §4 (`sec:GM_centeralized`), App. C, App. C.1, App. F | Diagonal Gaussian encoders/mixtures (`diagGaussianMeasure`, `diagGaussianMixture`), empirical KL barycenter optimality, per-label strong symmetry, mini-batch KL additivity, App. C.1 initializations ($\alpha^{(0)}, \sigma^{(0)}$, `kmeansPPCenterLaw`), stochastic update laws & clamped variance repair (`clampedStochasticVarUpdateLaw`), GM–GM KL estimates, and G–GM sandwich bounds (`gaussMixtureKl_sandwich`). |
| `Papers/arxiv_2502_15540/GaussianMixtureLossless.lean` | §4.1 (`sec:lossless_brief`), App. C.2 (`sec:lossless_single_view`) | Lossless $D_{\mathrm{var}}$, $D_{\mathrm{prod}}$, $D_{\mathrm{est}}$, E/M-step global optimality (`losslessDVar_eStep_optimality`, `losslessDVar_mStep_optimality`), convex moving updates, constant-normalizer EM surrogate (`losslessEstSurrogate_mStep_optimality`), raw variance stationarity counterexample, and lossless stochastic update properties + non-positive variance counterexample. |
| `Papers/arxiv_2502_15540/GaussianMixtureLossy.lean` | §4.2 (`sec:lossy_brief`), App. C.3 (part 1) | Perturbed latent convolution ($\hat{U}_1 + \hat{U}_2$), independent vs. coupled priors (`lossyIndepPrior`, `lossyCoupledPrior`) with opposing-bound counterexamples, E/M-step optimality (`lossyDVar_mStep_optimality`, `lossyOptVar`), repaired weighted self-attention identity (`lossyEResp_eq_weighted_attention`), raw attention counterexample, and §4.2 stochastic updates. |
| `Papers/arxiv_2502_15540/GaussianMixtureLossyEM.lean` | App. C.3 (`sec:lossy_single_view`, part 2) | Lossy `lossyDProd`, `lossyDEst`, sharpness separation (`lossyDProd_gt_indepPrior_klDiv_counterexample`), lossy EM surrogate majorizer (`lossyDEst_le_lossyEstSurrogate`), $\hat{\gamma} = (2\gamma+\beta)/3$ mean and $\varepsilon$-canceling variance optimality (`lossyEstSurrogate_mStep_optimality`), raw mean stationarity counterexample, and App. C.3 stochastic updates + `< -ε` variance counterexample (`lossy_raw_var_update_lt_neg_eps_counterexample`). |
| `Papers/arxiv_2502_15540.lean` | — | Root module publicly exporting all 10 paper modules. |
