# Harnessing Information in Incentive Design (`arXiv:2509.02493v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raj Kiriti Velicheti, Subhonmesh Bose, and Tamer Başar, *Harnessing Information in Incentive Design* (`arXiv:2509.02493v1`), covering incentive design games with complete information ($\mathfrak{G}_1$), Bayesian asymmetric information ($\mathfrak{G}_2$), agent-chosen Bayesian persuasion ($\mathfrak{G}_3$), and principal-chosen costly information acquisition ($\mathfrak{G}_4$) in both finite matrix games and scalar quadratic Gaussian games.

All definitions, intermediate lemmas, worked examples, and main theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing the compiled source `arxivCDC.tex` of Raj Kiriti Velicheti, Subhonmesh Bose, and Tamer Başar, *Harnessing Information in Incentive Design* (`arXiv:2509.02493v1`), together with compiling counterexamples and amended statements in Lean 4 under `Papers.arxiv_2509_02493`.

---

### 1. Missing Likelihood-Ratio Weight in the $\mathfrak{G}_4$ Reference-Prior Transformation (Section 3.2, lines 759 & 763)

- **Compiled source (`arxivCDC.tex`, lines 752–764)**: After defining the reference-prior posterior via Bayes' rule,
  $$\mu_s'(\theta_k) = \mu_s(\theta_k) \frac{\mu_0'(\theta_k)/\mu_0(\theta_k)}{\sum_{k'} \mu_s(\theta_{k'})\,\mu_0'(\theta_{k'})/\mu_0(\theta_{k'})},$$
  the source writes in line 759 (eq. (23)) that $\mathbb{E}_{\tau(\mu_0', \pi)}[H(\mu_s')] = \mathbb{E}_{\tau(\mu_0, \pi)}[\widetilde{H}(\mu_s)]$ (with $\widetilde{H}(\mu_s) = H(\mu_s')$), and deduces in the following Lemma (line 763) that
  $$J_{P,4}^\star(\mu_0) = {\sf co}[{\sf co}[J_{P,2}^\star - \kappa \widetilde{H}]](\mu_0) + \kappa.$$
- **Note**: Changing expectations from the signal distribution $P_{\mu_0', \pi}$ under the reference prior $\mu_0'$ to $P_{\mu_0, \pi}$ under the true prior $\mu_0$ introduces the Radon–Nikodym / likelihood-ratio weight
  $$L(\mu_s) := \sum_{k'} \mu_s(\theta_{k'}) \frac{\mu_0'(\theta_{k'})}{\mu_0(\theta_{k'})} = \frac{P_{\mu_0', \pi}(s)}{P_{\mu_0, \pi}(s)}$$
  from Alonso and Câmara (2016). Without the factor $L(\mu_s)$, both the expectation identity at line 759 (eq. (23)) and the resulting convexification formula at line 763 (Lemma 3) fail even on strictly positive two-state priors.
- **Compiling counterexamples (`Papers/arxiv_2509_02493/MatrixGames.lean`)**:
  - `counterexample_unweighted_ref_entropy_eq`: for $\mu_0 = (3/4, 1/4)$, uniform $\mu_0' = (1/2, 1/2)$, and binary signaling kernel $\pi(\theta_1) = (1/2, 1/2)$, $\pi(\theta_2) = (0, 1)$,
    $$\mathbb{E}_{\tau(\mu_0', \pi)}[H(\mu_s')] = \frac{3}{4} H(1/3, 2/3) \neq \frac{5}{8} H(1/3, 2/3) = \mathbb{E}_{\tau(\mu_0, \pi)}[\widetilde{H}(\mu_s)].$$
  - `counterexample_unweighted_lemma3`: for the $2 \times 1$ matrix game with $C_P(\theta_1) = (4; 0)$, $C_P(\theta_2) = (0; 4)$, $C_A = 0$, $\mu_0 = (3/4, 1/4)$, $\mu_0' = (1/2, 1/2)$, and $\kappa = 1$, the unweighted biconjugate value plus $1$ is strictly less than $2/3$, whereas every signaling channel gives
    $$J_{P,4}^\star(\mu_0) \ge \frac{\log(8/5)}{\log 2} > \frac{2}{3}.$$
- **Formalized statement**: Defining $\widetilde{H}_L(\mu_s) := L(\mu_s)\,H(\mu_s')$ (`weightedRefEntropy`), `expected_binaryEntropy_ref_eq_weighted` proves $\mathbb{E}_{\tau(\mu_0', \pi)}[H(\mu_s')] = \mathbb{E}_{\tau(\mu_0, \pi)}[\widetilde{H}_L(\mu_s)]$, and `optCostPG4_eq_simplexBiconjugate` (with two-state specialization `optCostPG4_fin_two_uniform_eq_simplexBiconjugate`) establishes
  $$J_{P,4}^\star(\mu_0) = {\sf co}[{\sf co}[J_{P,2}^\star - \kappa \widetilde{H}_L]](\mu_0) + \kappa\,H(\mu_0').$$

---

### 2. Omitted Extreme Points and Uniform-Pair Claim in Example 1 (Section 3.2, lines 626–666)

- **Compiled source (`arxivCDC.tex`, lines 626–666)**: For the matrix game `eq:ex.costs`, the source lists the vertex sets $\Xi_{ij}$ for $(i,j)\in[2]^2$ as
  - $\Xi_{1,1} = \{(0.5, 1)\}$,
  - $\Xi_{1,2} = \{(0, 0), (0, 1), (0.5, 1)\}$,
  - $\Xi_{2,1} = \{(0.5, 1), (1, 0)\}$,
  - $\Xi_{2,2} = \{(0.5, 1), (1, 0)\}$,
  represented by the top rows $(\gamma(v_1)_1, \gamma(v_2)_1)$, states (line 666) that *"There are four unique $\gamma$'s among $\Xi$'s,"* and immediately asserts that *"the objective function of (19) is the same when $\pi$ uniformly randomizes across any two among $\Xi_{11} \cup \ldots \cup \Xi_{22}$ and the minimum of (19) indeed occurs at such a signaling policy $\pi$."*
- **Discrepancies**:
  1. **Omitted vertices**: Three vertices are omitted from the enumeration:
     - $\Xi_{1,2} = \{(\gamma(v_1)_1, \gamma(v_2)_1) \in [0, 1/2] \times [0, 1]\}$ has four extreme points, omitting $(1/2, 0)$;
     - $\Xi_{2,1} = \{(\gamma(v_1)_1, \gamma(v_2)_1) \in [1/2, 1] \times [0, 1] : 2\gamma(v_1)_1 + \gamma(v_2)_1 \ge 2\}$ has three extreme points, omitting $(1, 1)$;
     - $\Xi_{2,2} = \{(\gamma(v_1)_1, \gamma(v_2)_1) \in [1/2, 1] \times [0, 1] : 2\gamma(v_1)_1 + \gamma(v_2)_1 \le 2\}$ has three extreme points, omitting $(1/2, 0)$.
     Across $\Xi_{1,1} \cup \Xi_{1,2} \cup \Xi_{2,1} \cup \Xi_{2,2}$, there are **$6$** pairwise distinct extreme-point matrices rather than $4$.
  2. **Uniform-pair randomization in `prog: g3_agent`**: Uniformly randomizing across an arbitrary pair in $\bigcup_{i,j}\Xi_{ij}$ under $\mu_0 = (2/5, 3/5)$ can violate the Principal obedience constraints of `prog: g3_agent` and yield objective $5/2 \neq 13/5$ (e.g. mixing $((0,0), (1/2, 1)) \in \Xi_{1,1}$ with $((0,1), (0, 0)) \in \Xi_{1,2}$), and even among feasible pairs in $\Xi_{1,2}$, mixing $((0,1), (1/2, 1))$ with $((0,1), (0, 1))$ yields objective $14/5 > 13/5 = J_{A,3}^\star(\mu_0)$. The minimum $13/5$ is attained by concentrating on the single optimal vertex $((0, 1), (0, 1))$ (`ex1_G3_uninformative_at_ex1Prior`).
- **Lean verification (`Papers/arxiv_2509_02493/MatrixExamples.lean`)**: `extremePoints_ex1_feasibleG2_00`, `extremePoints_ex1_feasibleG2_01`, `extremePoints_ex1_feasibleG2_10`, and `extremePoints_ex1_feasibleG2_11` determine all four extreme sets with equality; `ex1OmittedRecSignal01`, `ex1OmittedRecSignal10`, and `ex1OmittedRecSignal11` construct explicit `RecSignal ex1Game` inhabitants for the three omitted vertices; `ex1_extremePoints_union_card` proves that the union of extreme sets is in bijection with a `Fin 6` family of distinct matrices; and `ex1_unifPair_infeasible` and `ex1_unifPair_suboptimal` refute the uniform-pair claim via `unifPairKernel`. The Example 1 equilibrium costs (`optCostPG2_ex1Game`, `optCostAG2_ex1Game`, `optCostAG3_ex1Game`) remain unchanged.

---

### 3. Numerical $\mathfrak{G}_2$ and $\mathfrak{G}_4$ Values in Example 2 (Section 3.2, line 787)

- **Compiled source (`arxivCDC.tex`, line 787)**: For the matrix game `eq:ex.costs1` with prior $\mu_0(\theta_1) = 0.75$ and $\kappa = 2$, line 787 states that splitting to $\mu_s^+(\theta_1) = 0.87$ and $\mu_s^-(\theta_1) = 0.01$ gives Principal cost $1.88$ and Agent cost $1.75$ in $\mathfrak{G}_4$, and writes that in $\mathfrak{G}_2$ *"P incurs a cost of 2, while A incurs a cost of 1.75"* (whereas line 728 earlier gives $J_{A,2}^\star(\mu_0) = 2$).
- **Discrepancies**:
  1. **Agent $\mathfrak{G}_2$ cost**: At $\mu_0(\theta_1) = 3/4 > 80/159$, the unique Principal-optimal $\mathfrak{G}_2$ response induces Agent cost $J_{A,2}^\star(\mu_0) = 2 \neq 1.75$ (`optCost_ex2Game_G2_ex2Prior`, consistent with line 728).
  2. **Agent $\mathfrak{G}_4$ cost under the $(0.01, 0.87)$ split**: The Bayes-plausible weights for $(1/100, 87/100)$ averaging to $3/4$ are $(6/43, 37/43)$, under which Agent's expected equilibrium cost is
     $$\frac{6}{43}\left(1 + \frac{1}{100}\right) + \frac{37}{43} \cdot 2 = \frac{4003}{2150} \approx 1.86186 \neq 1.75$$
     (`ex2PaperSplit_agent_cost`).
  3. **Principal $\mathfrak{G}_4$ cost**: Under the likelihood-weighted $\mathfrak{G}_4$ objective (`optCostPG4`), the $(0.01, 0.87)$ split incurs Principal cost strictly exceeding $1.99 > 1.88$ (`ex2PaperSplit_principal_g4_gt`), and every finite signaling channel satisfies $J_{P,4}^\star(\mu_0, \pi) \ge 1.90 > 1.88$ (`ex2_g4_channel_lower_bound`, `lt_optCostPG4_ex2Game`). Note that plotting the unweighted formula of line 759 produces the curve shown in `g4_principal.png`, whose minimum convexified chord dips near $1.88$.
- **Amended quantitative comparison (`Papers/arxiv_2509_02493/MatrixExamples.lean`)**: The paper's qualitative ordering $J_{P,3}^\star(\mu_0) = 1 < J_{P,4}^\star(\mu_0) < 2 = J_{P,2}^\star(\mu_0)$ holds unconditionally under the sharp objective: the concrete split `(0.18, 0.78)` (`ex2ImprovedSplitKernel`) strictly improves on $\mathfrak{G}_2$ (`ex2ImprovedSplit_principal_g4_lt`, `optCostPG4_ex2Game_lt_optCostPG2`), while `lt_optCostPG4_ex2Game` and `ex2_G3_strictly_better_than_G4` establish $1.88 < 1.90 \le J_{P,4}^\star(\mu_0) < 2$ and $J_{P,3}^\star(\mu_0) = 1 < J_{P,4}^\star(\mu_0)$.

---

### 4. Reference-Prior Posterior Mean in Quadratic Gaussian $\mathfrak{G}_4$ (Section 4, line 906)

- **Compiled source (`arxivCDC.tex`, line 906)**: When passing the standard normal reference prior $\mu_0' = \mathcal{N}(0, 1)$ through the additive Gaussian channel $s = \theta + w$ ($w \sim \mathcal{N}(0, \sigma_w^2)$), line 906 writes the conditional posterior as
  $$\mathcal{N}\!\left(\frac{\sigma_w^2 s}{1 + \sigma_w^2},\; \frac{\sigma_w^2}{1 + \sigma_w^2}\right).$$
- **Note**: Specializing Bayes' rule (`eq:QG.posterior`, line 869) to $z_0 = 0$ and $\sigma_0^2 = 1$ gives posterior mean
  $$z_s' = \frac{\sigma_w^2 \cdot 0 + 1 \cdot s}{1 + \sigma_w^2} = \frac{s}{1 + \sigma_w^2}$$
  (`qgPosteriorMean_ref`), not $\frac{\sigma_w^2 s}{1 + \sigma_w^2}$. For $s \neq 0$, $\sigma_w > 0$, and $\sigma_w \neq 1$, these two means are distinct (`qgPosteriorMean_ref_ne_source_formula`).
- **Impact & invariance (`Papers/arxiv_2509_02493/QuadraticGaussian.lean`)**: Because canonical univariate Gaussian differential entropy `InformationTheory.diffEntropy` (`PaperLib/InformationTheory/Entropy/Differential.lean`) depends only on the posterior variance $\sigma_w^2 / (1 + \sigma_w^2)$ (`InformationTheory.diffEntropy_gaussianReal`, `InformationTheory.diffEntropy_gaussianReal_zero`, `gaussianDiffEntropy_ref_mean_invariant`, evaluating cleanly to $\bot$ at $\sigma_w = 0$), the differential entropy reduction $\frac{1}{2}\log(1 + \sigma_w^{-2})$ (`gaussianDiffEntropy_reduction`) and the Principal's $\mathfrak{G}_4$ cost formula `qgCostPG4` (`qgCostPG4_eq_integral_add_entropy_cost`) remain completely valid.

---

### 5. Entropy Logarithm Base in Figure 4 (`g4_principal4_lq.png`, Section 4, lines 909, 913, 924–932)

- **Compiled source (`arxivCDC.tex`, lines 909, 913, 924–932, Figure `fig:g4_principal1` / `g4_principal4_lq.png`)**: Lines 909 and 913 state the $\mathfrak{G}_4$ cost as
  $$J_{P,4}^\star(\mu_0, \pi) = \mathbb{E}[J_{P,2}^\star(\mu_s(s,\pi))] + \frac{\kappa}{2}\ln(1 + \sigma_w^{-2}),$$
  and lines 924–932 refer to Figure 4 (`g4_principal4_lq.png`, $z_0 = 1$, $\sigma_0 = 2$, $\beta \in \{0.5, 1\}$, $\kappa \in \{0.1, 2\}$), noting that at $\beta = 0.5$ noisy acquisition can beat $\mathfrak{G}_2$ while as $\kappa$ grows the Principal declines to acquire information.
- **Note**: The curves rendered in `g4_principal4_lq.png` actually plot $\mathbb{E}[J_{P,2}^\star] + \kappa \log_2(1 + \sigma_w^{-2})$ rather than $\frac{\kappa}{2}\ln(1 + \sigma_w^{-2})$ (for example, at $\sigma_w^2 = 5$, the four plotted heights $1.7977$, $2.2975$, $2.2485$, and $2.7483$ equal $\mathbb{E}[J_{P,2}^\star] + \kappa \log_2(6/5)$). Because $\log_2(x) / (\frac{1}{2}\ln x) = 2 / \ln 2 \approx 2.8854$, the written formula transitions from interior acquisition to $J_{P,2}^\star = 358/175$ at $\kappa = 864/175 \approx 4.9371$, whereas the base-2 plot shifts the threshold to $432 \ln 2 / 175 \approx 1.7111 < 2$. Consequently, at $\beta = 0.5$ and $\kappa = 2$, the written cost formula still achieves an interior strict improvement below $J_{P,2}^\star$, while the plotted curve in `g4_principal4_lq.png` remains strictly above $J_{P,2}^\star$ for every $\sigma_w > 0$.
- **Lean verification (`Papers/arxiv_2509_02493/QuadraticGaussian.lean`)**: `exists_qgCostPG4_lt_qgOptCostPG2_half` and `qgOptCostPG2_lt_qgCostPG4_half` establish the exact threshold $\kappa = 864/175$ for the written formula `qgCostPG4`, and `qgCostPG4_half_base2_kappa_two_gt` proves $J_{P,2}^\star < \mathrm{qgCostPG4}(1/2, 4/\ln 2, 1, 2, \sigma_w)$ for all $\sigma_w > 0$, matching `g4_principal4_lq.png`.

## Source & Attribution

- **Title**: *Harnessing Information in Incentive Design*
- **Author(s)**: Raj Kiriti Velicheti, Subhonmesh Bose, Tamer Başar
- **Copyright**: Copyright © 2025 Raj Kiriti Velicheti, Subhonmesh Bose, Tamer Başar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02493 (`arXiv:2509.02493v1`); arXiv cs.GT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2509.02493v1` (compiled source `arxivCDC.tex`, `header.tex`, and figures `principal_cost1.png`, `g3_agent.png`, `g4_principal.png`, `g4_principal4_lq.png`).
- **Complete Sections 2–4 coverage**:
  - **Finite matrix games (Section 3)**: LP formulations for $\mathfrak{G}_1$ and $\mathfrak{G}_2$; polytope compactness, convexity, and vertex finiteness; simultaneous two-stage Stackelberg attainment (`exists_optCostPG1State_attained`, `exists_optCostPG2_attained`, `exists_recSignal_optCostG2`); Principal's information rent (`optCostPG1_le_optCostPG2`); piecewise affinity via `TauCeti.IsPiecewiseAffineOn` and concavity of $J_{P,2}^\star$ (`isPiecewiseAffine_optCostPG2Fun`, `concaveOn_optCostPG2Fun`); Blackwell–Jensen benefit of information (`expectedPosteriorVal_optCostPG2Fun_le`); lower semicontinuity of $J_{A,2}^\star$ (`lowerSemicontinuous_optCostAG2Fun`); Fenchel biconjugate convexification of $J_{A,3}^\star$ and signal-cardinality attainment (`optCostAG3_eq_simplexBiconjugate`, `exists_kernel_optCostAG3`); action-recommendation LP equivalence (`optCostAG3_eq_optCostAG3RecLP`); sharp likelihood-weighted Alonso–Câmara change-of-prior identity and repaired $\mathfrak{G}_4$ convexification (`expected_binaryEntropy_ref_eq_weighted`, `optCostPG4_eq_simplexBiconjugate`); and full verification of both two-state examples (`ex1Game`, `ex2Game`).
  - **Quadratic Gaussian games (Section 4)**: Full-information team optimum (`qgCostP_qgTeam_le`, `qgCostP_qgTeam_eq_iff`), unique optimal affine slope (`qgSlope_unique_iff`), and global Stackelberg optimality (`qgOptCostPG1_le_integral`); affine mean feedback equilibrium (`qgCostA_qgBestRespG2_le`, `integral_qgCostP_G2`, `integral_qgCostA_G2`) and nonnegative price of ignorance vanishing iff $\sigma_0 = 0$ or $\beta = \sqrt{3} - 1$ (`qgOptCostPG1_le_qgOptCostPG2`, `qgOptCostPG2_eq_qgOptCostPG1_iff`); measure-theoretic `compProd` Bayesian posterior disintegration for the additive Gaussian channel (`gaussianPDFReal_channel_factorization`, `map_qgChannelJoint_eq_compProd`, `integral_qgChannelJoint_eq_iterated`); channel moments and persuasion slope limits (`tendsto_qgPersuasionSlope_zero`, `tendsto_qgPersuasionSlope_atTop`, `qgCostAG3_zero_le`, `strictAntiOn_qgCostAG3`, `tendsto_qgCostAG3_atTop`, `tendsto_qgCostPG3_atTop`); univariate Gaussian differential entropy reduction via `InformationTheory.diffEntropy` (`gaussianDiffEntropy_reduction`, `gaussianDiffEntropy_ref_mean_invariant`); and costly-monitoring comparisons at $\beta = 1$ and $\beta = 1/2$ (`qgOptCostPG1_lt_sInf_qgCostPG4_beta_one`, `exists_qgCostPG4_lt_qgOptCostPG2_half`, `qgOptCostPG2_lt_qgCostPG4_half`, `qgCostPG4_half_base2_kappa_two_gt`).
- **Paper-stated future work and discrepancies**: Vector-valued quadratic Gaussian games and unrestricted affine/nonlinear policies in $\mathfrak{G}_2$–$\mathfrak{G}_4$ are left to future work in the source paper (`arxivCDC.tex`, lines 805, 862, 903, 947); the paper's four figures illustrate the analytical cost and convexification curves proved here. Five statement discrepancies in `arXiv:2509.02493v1` (the omitted likelihood-ratio weight in $\mathfrak{G}_4$, omitted extreme points of $\Xi_{ij}$ and the uniform-pair claim in Example 1, numerical $\mathfrak{G}_2$/$\mathfrak{G}_4$ values in Example 2, the $\mathcal{N}(0, 1)$ posterior mean typo in QG $\mathfrak{G}_4$, and the $\log_2$ vs. $\frac{1}{2}\ln$ entropy scaling in Figure 4) are formally verified/disproved by compiling witnesses and replaced by sharp amended theorems; see `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2509_02493.lean`](Papers/arxiv_2509_02493/) | Public umbrella exporting all four paper modules |
| [`Papers/arxiv_2509_02493/Defs.lean`](Papers/arxiv_2509_02493/Defs.lean) | `MatrixGame`, `feasibleG1`, `feasibleG2`, `optCostPG1`/`AG1`/`PG2`/`AG2`/`AG3`/`PG4`, `toMatrixVec`, `RecSignal`, `binaryEntropy`, `weightedRefEntropy`, `unweightedRefEntropy` |
| [`Papers/arxiv_2509_02493/MatrixGames.lean`](Papers/arxiv_2509_02493/MatrixGames.lean) | Polytope compactness, vertex finiteness, piecewise affinity via `TauCeti.IsPiecewiseAffineOn`, Section 3 lemmas, recommendation LP equivalence, repaired Alonso–Câmara $\mathfrak{G}_4$ convexification, and unweighted counterexamples |
| [`Papers/arxiv_2509_02493/MatrixExamples.lean`](Papers/arxiv_2509_02493/MatrixExamples.lean) | Complete analysis of Examples 1 and 2, exact $\Xi_{ij}$ vertex enumerations (`6` distinct matrices), uniform-pair counterexamples (`ex1_unifPair_infeasible`, `ex1_unifPair_suboptimal`), and $\mathfrak{G}_1$–$\mathfrak{G}_4$ numerical bounds |
| [`Papers/arxiv_2509_02493/QuadraticGaussian.lean`](Papers/arxiv_2509_02493/QuadraticGaussian.lean) | Section 4 QG games $\mathfrak{G}_1$–$\mathfrak{G}_4$, Bayesian Gaussian `compProd` disintegration, `InformationTheory.diffEntropy` entropy reduction, and $\beta \in \{1, 1/2\}$ monitoring comparisons |
| [`PaperLib/Optimization/GameTheory/BayesianPersuasion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/BayesianPersuasion.lean) | Reusable finite-state Bayesian persuasion library: signaling kernels, Blackwell–Jensen bounds, Kamenica–Gentzkow splitting kernel, Alonso–Câmara heterogeneous priors, and simplex Fenchel convexification |

## Key Formalized Results

| Source Location | Lean Declaration (`Papers.arxiv_2509_02493.`) | Summary |
|:--- |:--- |:--- |
| Section 3.1 (line 502) | `optCostPG1_le_optCostPG2` | Information rent $J_{P,1}^\star(\mu_0) \le J_{P,2}^\star(\mu_0)$ |
| Lemma 1 (`lem: cvx_obj`) | `isPiecewiseAffine_optCostPG2Fun`, `concaveOn_optCostPG2Fun` | $J_{P,2}^\star$ is `TauCeti.IsPiecewiseAffineOn`, concave, and continuous |
| Section 3.2 (line 550) | `expectedPosteriorVal_optCostPG2Fun_le` | Blackwell–Jensen benefit $\mathbb{E}[J_{P,2}^\star(\mu_s)] \le J_{P,2}^\star(\mu_0)$ |
| Lemma 2 (`lem: g2_convexification`) | `optCostAG3_eq_simplexBiconjugate`, `exists_kernel_optCostAG3` | $J_{A,3}^\star(\mu_0) = {\sf co}[{\sf co}[J_{A,2}^\star]](\mu_0)$, attained on $\mathrm{Fin}\,\lvert\Theta\rvert$ |
| Program `prog: g3_agent` | `optCostAG3_eq_optCostAG3RecLP` | Equivalence with the extreme-point recommendation LP |
| Section 3.2 (`eq: g4_agent_min`, repaired) | `expected_binaryEntropy_ref_eq_weighted`, `optCostPG4_eq_simplexBiconjugate` | Likelihood-weighted change-of-prior identity and amended Lemma 3 |
| Example 1 (`eq:ex.costs`) | `optCostPG1_ex1Game_ex1Prior`, `optCostPG2_ex1Game`, `optCostAG3_ex1Game`, `ex1_extremePoints_union_card`, `ex1_unifPair_infeasible` | Exact $\mathfrak{G}_1$–$\mathfrak{G}_3$ values, $6$ distinct $\Xi_{ij}$ extreme matrices, and uniform-pair refutation |
| Example 2 (`eq:ex.costs1`) | `optCostPG2_ex2Game`, `optCostAG2_ex2Game`, `optCostAG3_ex2Game`, `lt_optCostPG4_ex2Game`, `optCostPG4_ex2Game_lt_optCostPG2` | Persuasion gain at $(3/4, 1/4)$ and strict separation $1 = J_{P,3}^\star < J_{P,4}^\star < 2 = J_{P,2}^\star$ |
| Section 4 (`Eq: g1_gamma_lq`) | `qgCostP_qgTeam_le`, `qgSlope_unique_iff`, `qgOptCostPG1_le_integral` | Full-info team optimum and unique optimal affine slope |
| Section 4 (`eq: affine_feedback`–859) | `qgOptCostPG2_sub_qgOptCostPG1_factored`, `qgOptCostPG2_eq_qgOptCostPG1_iff` | Affine mean feedback equilibrium and $J_{P,2}^\star = J_{P,1}^\star \iff \sigma_0 = 0 \vee \beta = \sqrt{3}-1$ |
| Section 4 (`eq:QG.posterior`–903) | `map_qgChannelJoint_eq_compProd`, `integral_qgCostA_G3`, `qgCostAG3_zero_le`, `strictAntiOn_qgCostAG3` | Gaussian Bayesian disintegration and persuasion regimes via $\mathrm{sgn}(f(\beta))$ |
| Section 4 (lines 906–932) | `gaussianDiffEntropy_reduction`, `qgOptCostPG1_lt_sInf_qgCostPG4_beta_one`, `exists_qgCostPG4_lt_qgOptCostPG2_half`, `qgCostPG4_half_base2_kappa_two_gt` | Entropy reduction $\frac{1}{2}\log(1+\sigma_w^{-2})$, $\beta=1$ vs. $\beta=1/2$ $\mathfrak{G}_4$ comparisons, and Fig. 4 $\log_2$ check |

## Verification

```bash
lake build PaperLib.Optimization.GameTheory.BayesianPersuasion
lake exe runLinter --no-build PaperLib.Optimization.GameTheory.BayesianPersuasion
lake exe module-system Papers.arxiv_2509_02493 PaperLib.Optimization.GameTheory.BayesianPersuasion
lake exe axioms --module Papers.arxiv_2509_02493
lake exe axioms --module PaperLib.Optimization.GameTheory.BayesianPersuasion
```
