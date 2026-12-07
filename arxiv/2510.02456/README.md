# Market-Driven Subset Selection for Budgeted Training (`arXiv:2510.02456v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ashish Jha, Valentin Leplat, and Anh Huy Phan, *"Market-Driven Subset
Selection for Budgeted Training"* (`arXiv:2510.02456v2`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. Three literal Section 4 claims
(`\label{prop:utility-recovery}`, and `\label{lem:bounded-influence}`) fail
as stated and are formally disproved below (`## Formalization Notes`) alongside sharp repaired
theorems.

## Formalization Notes

The notes below document four statement clarifications and counterexamples encountered when
formalizing Section 4 of Ashish Jha, Valentin Leplat, and Anh Huy Phan, *"Market-Driven Subset
Selection for Budgeted Training"*, `arXiv:2510.02456v2` (`elsarticle-template-num.tex`),
together with their Lean 4 counterexamples, repairs, and non-vacuity witnesses in
`Papers/arxiv_2510_02456/{TheoreticalAnalysis,UtilityRecovery,CoverageDiversity}.lean`.
Three literal statements in Section 4 (`elsarticle-template-num.tex:339-345`, `355-363`, `371-377`)
do not hold without sharpened hypotheses, and each has been formally disproved on standard Lean
axioms alongside its sharp repaired guarantee. Downstream results not formalized: none — all
Section 4 claims are proved in sharp repaired form alongside their counterexamples, and all
remaining sections depend only on Section 3 definitions.

---

### 1. Proposition 4.2 (`\label{prop:utility-recovery}`, `elsarticle-template-num.tex:339`, lines 339–345): Lower-Slope Condition and Signal-Count vs. Subset-Size Scaling

#### Source statement (`arXiv:2510.02456v2`, `elsarticle-template-num.tex:339`)

> **Proposition 4.2 (Utility Recovery with Weak Signals).** Assume that each signal function $f_m$
> is monotone increasing in true utility $U$ and that noise terms $\epsilon^{(m)}_i$ are
> independent sub-Gaussian with parameter $\sigma$. Let $\Gamma$ denote the minimum signal-to-noise
> ratio across signals. Select the top-$K$ examples by LMSR prices $p_\beta$. Then with probability
> at least $1-\delta$, the selected set achieves total utility at least
> $(1-\varepsilon)\,\mathrm{OPT}_K$, where
> $$\varepsilon = O\!\Big(\sigma \sqrt{\frac{\log(N/\delta)}{K\,\Gamma^2}}\Big).$$

#### Clarification and analysis

1. **Positive lower-slope requirement on $f_m$**: Weak monotonicity (`Monotone (f m)`) permits
   constant functions $f_m(u) = c$, for which the observations carry no utility information even
   when the noise vanishes ($\sigma = 0$). A quantitative lower-slope condition
   $f_m(u) - f_m(v) \ge \Gamma (u - v)$ for $u \ge v$ with $\Gamma > 0$ is needed to convert
   bounded score perturbations into bounded utility loss.
2. **Signal-count $M$ vs. subset-size $K$ in sub-Gaussian averaging**: In Algorithm 1
   (`elsarticle-template-num.tex`, lines 278, 282, and 297), $K$ denotes the **number of utility
   signals** (`signals \{\phi^{(k)}\}_{k=1}^K`, `where K is the number of signals`), whereas in
   Proposition 4.2 $K$ also denotes the **number of selected examples** (`Select the top-K
   examples`). Because top-$K$ selection is itemwise on $q_i = \sum_{m=1}^M w_m (f_m(U_i) +
   \epsilon^{(m)}_i)$, independent zero-mean sub-Gaussian noise averages across the $M$ signals
   rather than across the $K$ selected examples. Under $M = 1$ with $f_1(u) = u$ and independent
   symmetric Rademacher noise $\epsilon_i \in \{-2, +2\}$ (`HasSubgaussianMGF ... 4 μ`) on
   $N = 2K$ examples ($U_i \in \{0, 1\}$, $\mathrm{OPT}_K = K$), with probability at least $1/4$
   at least $K/2$ zero-utility items score higher than at least $K/2$ unit-utility items, so every
   top-$K$ subset recovers at most $\frac{1}{2}\mathrm{OPT}_K$ for every $K \ge 1$ — refuting the
   claimed $(1 - \delta)$ bound at rate $O(\sqrt{\log(2K/\delta)/K})$ for every $C > 0$ and
   $\delta \in (0, 1/4)$. Passing from the additive bound to the multiplicative form
   $(1 - \varepsilon)\mathrm{OPT}_K$ also requires $\mathrm{OPT}_K \ge K u_{\min} > 0$.

#### Lean counterexamples, amended statements, and witness (`UtilityRecovery.lean`)

- **Counterexamples**:
  - `Papers.arxiv_2510_02456.exists_monotone_signal_zero_noise_not_topK_utility_recovery`:
    degenerate constant monotone signal $f_m = 0$, $\epsilon = 0$ on `Fin 2`, yielding utility $0$
    against $\mathrm{OPT}_1 = 1$.
  - `Papers.arxiv_2510_02456.exists_single_signal_noise_topK_utility_zero_for_all_K`:
    realization-level deterministic perturbation $|\epsilon_i| \le 1$ on `Fin (2 * K)` with $M = 1$,
    $f_0(u) = u$, yielding utility $0$ against $\mathrm{OPT}_K = K$ for all $K \ge 1$.
  - `Papers.arxiv_2510_02456.exists_single_signal_subgaussian_prob_utility_recovery_fails`:
    true probabilistic counterexample under independent zero-mean sub-Gaussian Rademacher noise
    (`HasSubgaussianMGF ... 4 μ`) on `Fin (2 * K)` showing failure to recover $>\frac{1}{2}
    \mathrm{OPT}_K$ with probability at least $1/4$ for every $K \ge 1$.
  - `Papers.arxiv_2510_02456.not_prob_topK_utility_recovery_O_sqrt_inv_K`:
    for every $C > 0$ and $\delta \in (0, 1/4)$, exhibits $K \ge 1$ and an $M = 1$ sub-Gaussian
    instance with $U_i \in [0, 1]$, $\Gamma = 1$, and $\mathrm{OPT}_K = K$ where
    $C\sqrt{\log(2K/\delta)/K} < 1/2$ yet $(1 - C\sqrt{\log(2K/\delta)/K})K$ recovery holds with
    probability strictly less than $1 - \delta$.
- **Repaired statements and non-vacuity**:
  - `Papers.arxiv_2510_02456.topK_lmsrPrice_utility_recovery_additive`: $\sum_{i \in S} U_i \ge
    \mathrm{OPT}_K - 2K\Delta/\Gamma$ under lower slope $\Gamma > 0$ and noise bound $\Delta$.
  - `Papers.arxiv_2510_02456.topK_lmsrPrice_utility_recovery_multiplicative`:
    $(1 - 2\Delta/(\Gamma u_{\min}))\mathrm{OPT}_K \le \sum_{i \in S} U_i$.
  - `Papers.arxiv_2510_02456.measure_topK_lmsrPrice_utility_recovery_subgaussian`:
    across $M = |\text{signals}|$ independent sub-Gaussian signals (`HasSubgaussianMGF`), uniform
    recovery holds with probability at least $1 - 2 N \exp(-M \Delta^2 / (2 c))$.
  - `Papers.arxiv_2510_02456.nonvacuity_utility_recovery`: joint non-vacuity witness on `Fin 2`
    with $U \in \{0, 1\} \subset [0, 1]$, $M = 4$ signals, $\Gamma = 4$, $\Delta = 1$, and
    strictly positive success probability $1 - 4 e^{-2} > 0$.

---

### 2. Proposition 4.3 (`\label{prop:coverage}`, `elsarticle-template-num.tex:355`, lines 355–363): Dispersion vs. Variance and Covering Radius

#### Source statement (`arXiv:2510.02456v2`, `elsarticle-template-num.tex:355`)

> **Proposition 4.3 (Coverage with Diversity Signal).** Suppose a diversity signal based on
> centroid distance or $k$-nearest-neighbor anti-density receives weight $w_{\text{div}} > 0$ in
> the share computation. Then the selected subset $\mathcal{S}$ with $|\mathcal{S}| = K$ satisfies
> $$\mathrm{Var}_{\mathcal{S}}[\phi] \ge c \cdot \mathrm{Var}_{\mathcal{D}}[\phi] \quad \text{and}
> \quad r_{\text{cover}}(\mathcal{S}) = O\!\Big(\sqrt{\frac{d\log(N/\delta)}{K}}\Big),$$
> where $\phi$ denotes the embedding function, $c > 0$ is a constant depending on $w_{\text{div}}$,
> and $r_{\text{cover}}$ is the covering radius with probability $1-\delta$.

#### Clarification and analysis

1. **Global-centroid dispersion vs. within-subset variance**: Top-$K$ selection by centroid distance
   maximizes $\frac{1}{K}\sum_{i \in \mathcal{S}} \|\phi(x_i) - \mu_{\mathcal{D}}\|_2^2 \ge
   \mathrm{Var}_{\mathcal{D}}[\phi]$ (and under bounded non-diversity perturbations $|r_i| \le B$,
   at least $\frac{1}{2}\mathrm{Var}_{\mathcal{D}}[\phi] - 4(B/w_{\mathrm{div}})^2$). By the
   Huygens–Steiner identity $\frac{1}{K}\sum_{i \in \mathcal{S}}\|\phi(x_i)-\mu_{\mathcal{D}}\|_2^2
   = \mathrm{Var}_{\mathcal{S}}[\phi] + \|\mu_{\mathcal{S}}-\mu_{\mathcal{D}}\|_2^2$,
   within-subset variance $\mathrm{Var}_{\mathcal{S}}[\phi]$ collapses to $0$ when the $K$ points
   farthest from $\mu_{\mathcal{D}}$ cluster at a single point on one side of $\mu_{\mathcal{D}}$
   — for instance $K$ points at $3$ and $K+1$ points at $-2$ in $\mathbb{R}$ ($d = 1$), under both
   centroid distance and $k$-NN anti-density (and similarly for injective embeddings with distinct
   cluster spacings).
2. **Failure of deterministic $r_{\mathrm{cover}} = O(\sqrt{d\log(N/\delta)/K})$**: On the same
   clustered-outlier dataset ($K$ points at $3$, $K+1$ points at $-2$; or rescaled to $[-1, 1]$ at
   $1$ and $-2/3$), deterministic top-$K$ centroid-distance or $k$-NN selection selects only the
   positive cluster, leaving covering radius $r_{\mathrm{cover}}(\mathcal{S}) = 5$ (or $5/3$ in the
   unit ball) independent of $K$ for every $K \ge 1$, refuting any $O(\sqrt{d\log(N/\delta)/K})$
   bound with probability $1 \ge 1 - \delta$. Moreover, even on a uniform grid in $[0, 1]^3$ ($d=3$),
   any $K$-element subset covers at most $K(2\lfloor r m \rfloor + 1)^3$ grid points, forcing
   $r_{\mathrm{cover}}(\mathcal{S}) = \Omega(K^{-1/3}) \gg \sqrt{3\log(N/\delta)/K}$ for large $K$.
3. **Probabilistic repair via i.i.d. LMSR sampling**: Sampling $K$ points i.i.d. from the LMSR
   price measure (`lmsrPriceMeasure`) achieves $r_{\mathrm{cover}}(\mathcal{S}(\omega)) \le r$ with
   probability at least $1 - N e^{-K\alpha}$ whenever every $r$-ball around points of $\mathcal{D}$
   carries LMSR mass at least $\alpha$, yielding $r = \sqrt{d\log(N/\delta)/(cK)}$ under quadratic
   ball-mass regularity and $\sqrt{d}(\log(N/\delta)/(cK))^{1/d}$ under $d$-dimensional ball-mass
   regularity.

#### Lean counterexamples, amended statements, and witness (`CoverageDiversity.lean`)

- **Counterexamples**:
  - `Papers.arxiv_2510_02456.exists_topK_diversity_embeddingVariance_zero`: 5-point dataset
    `(3, 3, -2, -2, -2)` with $\mathrm{Var}_D = 6$, $\mathrm{Var}_S = 0$, $r_{\mathrm{cover}} = 5$.
  - `Papers.arxiv_2510_02456.exists_topK_centroid_coveringRadius_const_for_all_K`: for all
    $K \ge 1$, $\beta > 0$, $w_{\mathrm{div}} > 0$, top-$K$ centroid selection has $\mathrm{Var}_S = 0$
    and $r_{\mathrm{cover}} = 5$.
  - `Papers.arxiv_2510_02456.not_prob_centroid_coveringRadius_O_sqrt_log_div_K`: refutation inside
    the unit ball ($\|\phi_i\| \le 1$) for every $C > 0$, $d \ge 1$, $\delta \in (0, 1)$ with
    probability $1 \ge 1 - \delta$.
  - `Papers.arxiv_2510_02456.exists_topK_knn_diversity_embeddingVariance_zero` and
    `Papers.arxiv_2510_02456.exists_topK_knn_injective_coveringRadius_and_low_variance`: 5-point
    ($k = 3$) and general injective ($K \ge k \ge 1$) $k$-NN counterexamples collapsing
    $\mathrm{Var}_S \le \eta$ with $r_{\mathrm{cover}} \ge 4$.
  - `Papers.arxiv_2510_02456.not_coveringRadius_O_sqrt_log_div_K_dim_three`: `[0, 1]^3` uniform
    grid volumetric barrier against deterministic $O(\sqrt{3\log(N/\delta)/K})$ covers.
- **Repaired statements and non-vacuity**:
  - `Papers.arxiv_2510_02456.meanSqDistFrom_eq_embeddingVariance_add_norm_sub_sq`: Huygens–Steiner
    identity on real inner product spaces.
  - `Papers.arxiv_2510_02456.embeddingVariance_le_meanSqDistFrom_of_isTopKSubset`,
    `Papers.arxiv_2510_02456.embeddingVariance_le_meanSqDistFrom_of_isTopKSubset_lmsrPrice`, and
    `Papers.arxiv_2510_02456.meanSqDistFrom_ge_of_isTopKSubset_lmsrPrice_multiSignal`:
    global-centroid dispersion bounds (single-signal and bounded multi-signal).
  - `Papers.arxiv_2510_02456.embeddingVariance_ge_of_isTopKSubset_of_centroid_shift_le`:
    within-subset variance bound under bounded centroid shift.
  - `Papers.arxiv_2510_02456.measure_coveringRadius_le_lmsrSample`,
    `Papers.arxiv_2510_02456.measure_coveringRadius_le_sqrt_log_div`, and
    `Papers.arxiv_2510_02456.measure_coveringRadius_le_rpow_dim`: repaired high-probability
    covering-radius guarantees under i.i.d. LMSR sampling.
  - `Papers.arxiv_2510_02456.nonvacuity_coverage_diversity`: symmetric 4-point joint witness
    satisfying both variance preservation and probabilistic covering radius simultaneously.

---

### 3. Lemma 4.4 (`\label{lem:bounded-influence}`, `elsarticle-template-num.tex:371`, lines 371–377): Reciprocal Liquidity Scaling $\beta^{-1}$ vs. $\beta$

#### Source statement (`arXiv:2510.02456v2`, `elsarticle-template-num.tex:371`)

> **Lemma 4.4 (Bounded Influence Under Corruption).** Suppose all signals are clipped to
> $[-\tau, \tau]$ after standardization. Consider corruption of signal $m^\star$ by replacing
> $z_{i,m^\star}$ with $(1-\varepsilon)z_{i,m^\star} + \varepsilon\eta_i$ where $|\eta_i|\leq\tau$
> and $\varepsilon\in[0,1]$. Let $p$ and $p'$ denote prices before and after corruption. Then:
> $$\|p'-p\|_1 \leq 2\,\beta\,\tau\,\varepsilon\,w_{m^\star}.$$

#### Clarification and analysis

Because $p_i(q) = [\mathrm{softmax}(q/\beta)]_i$ divides by $\beta > 0$, its Jacobian scales as
$\beta^{-1}$ rather than $\beta$, yielding $\|p' - p\|_1 \le 2\tau\varepsilon w_{m^\star} / \beta$
for all $\beta > 0$ (`Papers.arxiv_2510_02456.sum_abs_lmsrPrice_corruptSignal_sub_le_div_beta`),
and the literal bound $2\beta\tau\varepsilon w_{m^\star}$ when $\beta \ge 1$
(`Papers.arxiv_2510_02456.sum_abs_lmsrPrice_corruptSignal_sub_le_mul_beta`), while $\beta = 1/2$
violates the $\beta$-linear bound (`Papers.arxiv_2510_02456.exists_corruptSignal_l1_gt_mul_beta_of_beta_half`).
A non-vacuity witness at the default $\beta = 2$ is proved in
`Papers.arxiv_2510_02456.nonvacuity_bounded_influence`.

---

### 4. Proposition 4.1 (`\label{prop:maxent}`, `elsarticle-template-num.tex:308`) & Figure 3: Slater Multiplier Existence

In `TheoreticalAnalysis.lean`, `Papers.arxiv_2510_02456.exists_expFamilyDist_expectedSignal_eq_of_strictlyPositiveFeasible`
and `Papers.arxiv_2510_02456.isGreatest_shannonEntropy_of_strictlyPositiveFeasible` prove existence
of Lagrange multipliers $\lambda$, global maximum-entropy optimality, and uniqueness directly from
Slater's strictly positive interior moment feasibility hypothesis. The 2-point boundary
counterexample `Papers.arxiv_2510_02456.exists_boundaryFeasible_not_expFamilyDist` verifies that
strict interior positivity is necessary for finite multipliers,
`Papers.arxiv_2510_02456.monotoneOn_shannonEntropy_lmsrPrice` proves monotonicity of price
entropy in liquidity $\beta > 0$ (Figure 3, panel 3), and `Papers.arxiv_2510_02456.nonvacuity_maxEnt`
provides a non-degenerate `Fin 3` witness with two linearly independent signals.

## Source & Attribution

- **Title**: Market-Driven Subset Selection for Budgeted Training
- **Authors**: Ashish Jha, Valentin Leplat, and Anh Huy Phan
- **Copyright**: Copyright © 2025 Ashish Jha, Valentin Leplat, and Anh Huy Phan (retained under the
  Creative Commons Attribution 4.0 International license).
- **Source**: `arXiv:2510.02456v2` (<https://arxiv.org/abs/2510.02456>); staged LaTeX source in
  `elsarticle-template-num.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2510_02456.lean`
  and `Papers/arxiv_2510_02456/*.lean`) and its accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated formalization adapted from the source preprint, translating and
  formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

The formalization covers all mathematical definitions, pricing equations, selection algorithms,
utility signal formulations, topic-conditional standardization and outlier-clipping transformations,
balance metrics, and Section 4 theory in `arXiv:2510.02456v2` on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), explicitly disproving three unguarded Section 4 claims and
proving their sharp repaired theorems (`## Formalization Notes`):

1. **Market-Based Data Selection Framework (Section 3, `MarketFramework.lean`)**:
   - The Logarithmic Market Scoring Rule (LMSR) cost function
     $C(q) = \beta \log\big(\sum_{j \in s} e^{q_j / \beta}\big)$ (`Papers.arxiv_2510_02456.lmsrCost`) and
     implied softmax price distribution $p_i(q) = \frac{\partial C}{\partial q_i} =
     [\mathrm{softmax}(q/\beta)]_i$ (`Papers.arxiv_2510_02456.lmsrPrice`), including coordinate and path
     derivatives, convexity on $\mathbb{R}^s$, bounded market-maker loss $\beta \log |s|$,
     monotonicity and uniqueness up to additive shifts, proper scoring rule optimality for rational
     traders, binary LMSR mechanics, and the $\beta \to \infty$ uniform-smoothing limit.
   - Multi-signal linear share aggregation $q_i = \sum_{m \in \mathcal{M}} w_m \tilde{s}^{(m)}_i$
     (`Papers.arxiv_2510_02456.aggregateShare`), token-aware length-biased selection scores
     $\rho_i = p_i / \ell_i^\gamma$ (`Papers.arxiv_2510_02456.tokenSelectionScore`), topic-separable LMSR
     markets $C(q) = \sum_{t \in \mathcal{T}} \alpha_t \beta_t \log\big(\sum_{j \in \mathcal{I}_t}
     e^{q_j / \beta_t}\big)$ (`Papers.arxiv_2510_02456.topicLmsrCost`, `Papers.arxiv_2510_02456.topicLmsrPrice`,
     `Papers.arxiv_2510_02456.proportionalTopicBudget`), and Algorithm 1 greedy token-budgeted subset
     selection (`Papers.arxiv_2510_02456.greedyTokenSelect`, `Papers.arxiv_2510_02456.greedyTokenSelectFinset`).
2. **Maximum Entropy & Corruption Robustness (Sections 4.1 & 4.4, `TheoreticalAnalysis.lean`)**:
   - **Maximum-Entropy Characterization**: Exact Kullback–Leibler divergence
     gap identity, global uniqueness, and Slater Lagrange-multiplier existence for maximizing
     Shannon entropy $H(p) = -\sum_{i \in s} p_i \log p_i$ under linear signal-moment constraints
     $\mathbb{E}_p[s^{(m)}] = \bar{s}^{(m)}$, recovering LMSR prices at $\lambda_m = w_m / \beta$,
     plus monotonicity of price entropy in $\beta > 0$ (Figure 3).
   - **Robustness to Signal Corruption**: Mean-Value-Theorem proof
     of the sharp $\ell_\infty \to \ell_1$ softmax Lipschitz bound
     $\|p_\beta(q') - p_\beta(q)\|_1 \le \|q' - q\|_\infty / \beta$, yielding the universal
     single-signal corruption bound $\|p' - p\|_1 \le 2 \tau \varepsilon w_{m^\star} / \beta$ for
     all $\beta > 0$, the literal bound $\|p' - p\|_1 \le 2 \beta \tau \varepsilon w_{m^\star}$ for
     $\beta \ge 1$, a counterexample at $\beta = 1/2$, and a witness at $\beta = 2$.
3. **Utility Recovery Under Noisy Signals (Section 4.2, `UtilityRecovery.lean`)**:
   - Equivalence between top-$K$ selection by LMSR prices and by aggregated shares for $\beta > 0$,
     deterministic additive and multiplicative $(1 - \varepsilon)\mathrm{OPT}_K$ utility recovery
     bounds under lower-bounded monotone signal slopes $\Gamma > 0$, probabilistic Hoeffding/Chernoff
     concentration across $M$ independent sub-Gaussian noise terms (`HasSubgaussianMGF`), both
     deterministic and true $(1 - \delta)$ probabilistic counterexamples for $M = 1$, and a joint
     non-vacuity witness with $U_i \in [0, 1]$.
4. **Coverage and Diversity Guarantees (Section 4.3, `CoverageDiversity.lean`)**:
   - Reuses `Optimization.coveringRadius` (`PaperLib.Optimization.Combinatorial.FarthestPointClustering`)
     and `Finset.centroid` (`Mathlib.LinearAlgebra.AffineSpace.Centroid`), establishing the
     Huygens–Steiner parallel-axis decomposition, single- and multi-signal global-centroid dispersion
     preservation, bounded-shift variance guarantees, centroid-distance and $k$-NN counterexamples
     (including injective $k$-NN and $[0, 1]^3$ grid barriers), and repaired i.i.d. LMSR sampling
     covering-radius bounds.
5. **Utility Signals, Preprocessing, and End-to-End Pipeline (Sections 5–6, `UtilitySignals.lean`)**:
   - Token-level negative log-likelihood uncertainty (`Papers.arxiv_2510_02456.uncertaintySignal`),
     $k$-NN anti-density rarity (`Papers.arxiv_2510_02456.raritySignal`), cluster-centroid and
     combined diversity (`Papers.arxiv_2510_02456.centroidDiversitySignal`,
     `Papers.arxiv_2510_02456.combinedDiversitySignal`), and paraphrase-invariance reward-variance
     robustness (`Papers.arxiv_2510_02456.paraphraseRobustnessSignal`).
   - Topic-conditional z-score standardization (`Papers.arxiv_2510_02456.zScoreStandardize`),
     empirical quartiles and median/IQR standardization (`Papers.arxiv_2510_02456.topicMedian`,
     `Papers.arxiv_2510_02456.topicIQR`, `Papers.arxiv_2510_02456.robustStandardize`),
     rank-to-$[0, 1]$ normalization (`Papers.arxiv_2510_02456.rankNormalize`), and $[-\tau, \tau]$
     outlier clipping (`Papers.arxiv_2510_02456.clipSignal`).
   - Default hyperparameters ($\beta = 2.0$, $\gamma = 1.6$), label-balance deviation
     (`Papers.arxiv_2510_02456.labelBalanceDeviation`), and end-to-end 4-example multi-topic and
     median/IQR verification witnesses. Empirical GPU fine-tuning runs on GSM8K and AGNews in Section 6
     are external empirical evaluations and are not modeled as formal theorems.

## Section-to-Module Mapping

| Source location (`elsarticle-template-num.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 3.1 | `MarketFramework.lean` | `Papers.arxiv_2510_02456.lmsrCost`, `Papers.arxiv_2510_02456.lmsrPrice`, `Papers.arxiv_2510_02456.isSimplexWeightOn_lmsrPrice`, `Papers.arxiv_2510_02456.hasDerivAt_lmsrCost_update`, `Papers.arxiv_2510_02456.convexOn_univ_lmsrCost`, `Papers.arxiv_2510_02456.expectedTraderUtility_le`, `Papers.arxiv_2510_02456.binaryLmsrCost`, `Papers.arxiv_2510_02456.binaryLmsrPrice`, `Papers.arxiv_2510_02456.tendsto_lmsrPrice_atTop` |
| Section 3.2 | `MarketFramework.lean` | `Papers.arxiv_2510_02456.aggregateShare`, `Papers.arxiv_2510_02456.uniformSignalWeight`, `Papers.arxiv_2510_02456.sum_uniformSignalWeight`, `Papers.arxiv_2510_02456.aggregateShare_uniformSignalWeight` |
| Section 3.3 | `MarketFramework.lean` | `Papers.arxiv_2510_02456.tokenSelectionScore`, `Papers.arxiv_2510_02456.tokenSelectionScore_zero`, `Papers.arxiv_2510_02456.tokenSelectionScore_one`, `Papers.arxiv_2510_02456.tokenSelectionScore_le_of_le_of_ge` |
| Section 3.4 (`\label{sec:topic-markets}`, Eq. 7) | `MarketFramework.lean`, `UtilitySignals.lean` | `Papers.arxiv_2510_02456.topicGroup`, `Papers.arxiv_2510_02456.topicLmsrCost`, `Papers.arxiv_2510_02456.topicLmsrPrice`, `Papers.arxiv_2510_02456.hasDerivAt_topicLmsrCost_update`, `Papers.arxiv_2510_02456.sum_topicLmsrPrice`, `Papers.arxiv_2510_02456.proportionalTopicBudget`, `Papers.arxiv_2510_02456.zScoreStandardize`, `Papers.arxiv_2510_02456.sum_zScoreStandardize_topicGroup_eq_zero`, `Papers.arxiv_2510_02456.mean_sq_zScoreStandardize_topicGroup_eq_one` |
| Section 3.5 | `MarketFramework.lean` | `Papers.arxiv_2510_02456.greedyTokenSelect`, `Papers.arxiv_2510_02456.greedyTokenSelectFinset`, `Papers.arxiv_2510_02456.greedyTokenSelectFinset_subset`, `Papers.arxiv_2510_02456.sum_greedyTokenSelect_le_budget`, `Papers.arxiv_2510_02456.sum_greedyTokenSelectFinset_le_budget` |
| Section 4.1 | `TheoreticalAnalysis.lean` | `Papers.arxiv_2510_02456.shannonEntropy`, `Papers.arxiv_2510_02456.expectedSignal`, `Papers.arxiv_2510_02456.expFamilyDist`, `Papers.arxiv_2510_02456.shannonEntropy_expFamilyDist_sub_eq_sum_klFun`, `Papers.arxiv_2510_02456.exists_expFamilyDist_expectedSignal_eq_of_strictlyPositiveFeasible`, `Papers.arxiv_2510_02456.isGreatest_shannonEntropy_of_strictlyPositiveFeasible`, `Papers.arxiv_2510_02456.exists_boundaryFeasible_not_expFamilyDist`, `Papers.arxiv_2510_02456.expFamilyDist_div_eq_lmsrPrice`, `Papers.arxiv_2510_02456.monotoneOn_shannonEntropy_lmsrPrice`, `Papers.arxiv_2510_02456.nonvacuity_maxEnt` |
| Section 4.2 | `UtilityRecovery.lean` | `Papers.arxiv_2510_02456.IsTopKSubset`, `Papers.arxiv_2510_02456.isTopKSubset_lmsrPrice_iff`, `Papers.arxiv_2510_02456.noisySignal`, `Papers.arxiv_2510_02456.topK_lmsrPrice_utility_recovery_additive`, `Papers.arxiv_2510_02456.topK_lmsrPrice_utility_recovery_multiplicative`, `Papers.arxiv_2510_02456.measure_topK_lmsrPrice_utility_recovery_subgaussian`, `Papers.arxiv_2510_02456.exists_monotone_signal_zero_noise_not_topK_utility_recovery`, `Papers.arxiv_2510_02456.exists_single_signal_noise_topK_utility_zero_for_all_K`, `Papers.arxiv_2510_02456.exists_single_signal_subgaussian_prob_utility_recovery_fails`, `Papers.arxiv_2510_02456.not_prob_topK_utility_recovery_O_sqrt_inv_K`, `Papers.arxiv_2510_02456.nonvacuity_utility_recovery` |
| Section 4.3 | `CoverageDiversity.lean` | `Finset.centroid`, `Papers.arxiv_2510_02456.embeddingVariance`, `Papers.arxiv_2510_02456.meanSqDistFrom`, `Papers.arxiv_2510_02456.coveringRadius`, `Papers.arxiv_2510_02456.meanSqDistFrom_eq_embeddingVariance_add_norm_sub_sq`, `Papers.arxiv_2510_02456.embeddingVariance_le_meanSqDistFrom_of_isTopKSubset_lmsrPrice`, `Papers.arxiv_2510_02456.meanSqDistFrom_ge_of_isTopKSubset_lmsrPrice_multiSignal`, `Papers.arxiv_2510_02456.embeddingVariance_ge_of_isTopKSubset_of_centroid_shift_le`, `Papers.arxiv_2510_02456.exists_topK_diversity_embeddingVariance_zero`, `Papers.arxiv_2510_02456.exists_topK_centroid_coveringRadius_const_for_all_K`, `Papers.arxiv_2510_02456.not_prob_centroid_coveringRadius_O_sqrt_log_div_K`, `Papers.arxiv_2510_02456.exists_topK_knn_diversity_embeddingVariance_zero`, `Papers.arxiv_2510_02456.exists_topK_knn_injective_coveringRadius_and_low_variance`, `Papers.arxiv_2510_02456.not_coveringRadius_O_sqrt_log_div_K_dim_three`, `Papers.arxiv_2510_02456.measure_coveringRadius_le_lmsrSample`, `Papers.arxiv_2510_02456.measure_coveringRadius_le_sqrt_log_div`, `Papers.arxiv_2510_02456.measure_coveringRadius_le_rpow_dim`, `Papers.arxiv_2510_02456.nonvacuity_coverage_diversity` |
| Section 4.4 | `TheoreticalAnalysis.lean` | `Papers.arxiv_2510_02456.corruptSignal`, `Papers.arxiv_2510_02456.abs_aggregateShare_corruptSignal_sub_le`, `Papers.arxiv_2510_02456.sum_abs_lmsrPrice_sub_le`, `Papers.arxiv_2510_02456.sum_abs_lmsrPrice_corruptSignal_sub_le_div_beta`, `Papers.arxiv_2510_02456.sum_abs_lmsrPrice_corruptSignal_sub_le_mul_beta`, `Papers.arxiv_2510_02456.exists_corruptSignal_l1_gt_mul_beta_of_beta_half`, `Papers.arxiv_2510_02456.nonvacuity_bounded_influence` |
| Section 5.1–5.5 (`\label{sec:signals}`, Equations 15–20) | `UtilitySignals.lean` | `Papers.arxiv_2510_02456.uncertaintySignal`, `Papers.arxiv_2510_02456.uncertaintySignal_const`, `Papers.arxiv_2510_02456.raritySignal`, `Papers.arxiv_2510_02456.clusterCentroid`, `Papers.arxiv_2510_02456.centroidDiversitySignal`, `Papers.arxiv_2510_02456.combinedDiversitySignal`, `Papers.arxiv_2510_02456.paraphraseRobustnessSignal`, `Papers.arxiv_2510_02456.topicMedian`, `Papers.arxiv_2510_02456.topicIQR`, `Papers.arxiv_2510_02456.robustStandardize`, `Papers.arxiv_2510_02456.rankNormalize`, `Papers.arxiv_2510_02456.clipSignal` |
| Section 6 | `UtilitySignals.lean` | `Papers.arxiv_2510_02456.defaultLiquidity`, `Papers.arxiv_2510_02456.defaultLengthBias`, `Papers.arxiv_2510_02456.labelBalanceDeviation`, `Papers.arxiv_2510_02456.labelBalanceDeviation_eq_zero_iff`, `Papers.arxiv_2510_02456.isSimplexWeightOn_benchmarkPrice`, `Papers.arxiv_2510_02456.benchmarkScore_strict_order`, `Papers.arxiv_2510_02456.sum_benchmarkSelectedFinset_le_budget`, `Papers.arxiv_2510_02456.robustStandardize_fin4_witness` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2510_02456'`
- See `## Formalization Notes` for statement clarifications, counterexamples, repaired
  guarantees, and non-vacuity witnesses.
