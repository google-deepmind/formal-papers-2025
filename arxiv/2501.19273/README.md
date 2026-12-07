# Model Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Millen Kanabar and Michael Gastpar, *"Model Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation"* (`arXiv:2501.19273v4`, *IEEE Transactions on Information Theory*, 2026).

## Formalization Notes

The notes below record minor statement discrepancies and tacit side conditions identified in the compiled LaTeX source (`arXiv:2501.19273v4`, Millen Kanabar and Michael Gastpar, *"Model Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation"*, *IEEE Transactions on Information Theory*, 2026) during Lean 4 formalization, together with compiling counterexamples and sharp amended theorems in `namespace Papers.arxiv_2501_19273`.

---

### 1. Alphabet-Size Condition $k \ge 2$ and Evaluation Argument $h_t(1/(4k))$ in Theorem 1

- **Source location**: Section III-A, Theorem 1 (`lines 194–201`).
- **Note**:
  1. Theorem 1 states the $\ell_2^2$ and $\ell_1$ minimax lower bounds whenever $\sum_{i \in [0:t]} n_i \alpha_i^2 + h_t(\epsilon) \ge k/4$ without explicitly stating $k \ge 2$ in the theorem statement (Appendix A, line 438, notes that $k$ is assumed even and odd $k$ reduces to $k - 1$).
  2. Line 200 writes $h_t(\epsilon)$ in place of $h_t(\sfrac{1}{4k})$ (compare eqs. (1)–(2) on lines 198–199).
- **Counterexample (`Papers.arxiv_2501_19273.not_minimaxL2SqRisk_ge_of_eq_one`, `Papers.arxiv_2501_19273.not_minimaxL1Risk_ge_of_eq_one` in `LowerBounds.lean`)**:
  At $k = 1$, $t = 0$, $n_0 = 1$, and $\alpha_0 = 1$, the threshold condition $1 \ge 1/4$ holds, whereas the $1$-simplex $\Delta_1$ is a singleton (`subsingleton_stdSimplex_fin_one`), so $r^{\ell_2^2}_{0, 1} = r^{\ell_1}_{0, 1} = 0$, strictly below the positive RHS of eqs. (1)–(2).
- **Amended formalization**:
  `minimaxL2SqRisk_ge` and `minimaxL1Risk_ge` (`LowerBounds.lean`) state the exact $1/512$ and $\sqrt{k/4096}$ lower bounds for all integers $k \ge 2$ (both even and odd) with $\alpha_0 = 1$ and $\sum_{i=0}^t n_i \alpha_i^2 + h_t(1/(4k)) \ge k/4$.

---

### 2. Pinsker Inequality Factor $1/2$ and Coordinate Indexing in Appendix E

- **Source location**: Appendix E, proof of Lemma 7 (`lines 668–701`).
- **Note**:
  1. The $\ell_2^2$ lower-bound step omits the coordinate index $j$ and the paired coordinate $j + k/2$, writing $(\hat{P}_t - 1/k - v_j \delta/k)^2$ instead of $(\hat{P}_t[j] - 1/k - v_j \delta/k)^2 + (\hat{P}_t[j + k/2] - 1/k + v_j \delta/k)^2$ (which supplies the factor $2$ yielding $2\delta^2 / k^2$ in the subsequent indicator-penalty bound).
  2. Step $(c)$ in the total-variation-to-KL bound applies Pinsker's inequality $\|\mu - \nu\|_{\mathrm{TV}} \le \sqrt{D_{\mathrm{KL}}(\mu \| \nu) / 2}$ without the $1/2$ factor inside the square root; retaining that $1/2$ factor is precisely what yields $D_{\mathrm{KL}} \le 1/2 \implies \sqrt{D_{\mathrm{KL}}/2} \le 1/2$ and thus the exact constants $1/512$ and $\sqrt{k/4096}$ in Theorem 1.
- **Formalization**:
  `assouad_pointwise_l2SqLoss_ge`, `assouad_pointwise_l1Loss_ge`, and `assouad_core_kl_lower_bound` (`Assouad.lean`) retain both the paired coordinates $(j, j + \lfloor k/2 \rfloor)$ and the $1/2$ factor in Pinsker's inequality (`TauCeti.two_mul_sq_measureReal_sub_le_klDiv`), establishing Lemma 7 (`iSup_integral_l2SqLoss_ge_assouad_kl`, `iSup_integral_l1Loss_ge_assouad_kl`) and Theorem 1 with the paper's exact numerical constants.

---

### 3. Initial Batch Positivity $n_0 > 0$ and Schedule Condition in Theorem 2

- **Source location**: Section III-A, Theorem 2 (`lines 211–217`) and Section IV-B (`lines 286–289`).
- **Note**:
  1. Theorem 2 divides by $\sum_{i=0}^t n_i \alpha_i^2$, which requires $n_0 > 0$ (together with $\alpha_0 = 1$ from Definition 1, line 171) so the denominator is strictly positive.
  2. Without the schedule condition $n_i \alpha_i \le \sum_{j=0}^i n_j \alpha_j^2$, the linear-combination weight $w_i = \frac{n_i \alpha_i}{\sum_{j=0}^i n_j \alpha_j^2}$ can exceed $1$, causing the unprojected linear estimator to take negative coordinates outside $\Delta_k$.
- **Counterexample (`Papers.arxiv_2501_19273.not_linearNextCoord_mem_simplex_of_schedule_violated` in `UpperBounds.lean`)**:
  At $k = 2$, $n_0 = 1$, $n_1 = 10$, $\alpha_1 = 1/2$, $n_1 \alpha_1 = 5 > 3.5 = n_0 \alpha_0^2 + n_1 \alpha_1^2$; when $\hat{P}_0 = (1, 0)$ and $\hat{p}_{\mathrm{emp}}(X_1^{10}) = (0, 1)$, the unprojected first coordinate is $1 - 10/7 = -3/7 < 0$.
- **Formalization**:
  `worstCaseL2SqRisk_linearSelfConsumingEst_le` (`UpperBounds.lean`) proves Theorem 2 under $n_0 > 0$, $\alpha_0 = 1$, and $n_i \alpha_i \le \sum_{j=0}^i n_j \alpha_j^2$. `worstCaseL2SqRisk_projectedSelfConsumingEst_le` and `worstCaseL1Risk_projectedSelfConsumingEst_le` formalize the Euclidean-simplex-projected estimator (`projectToStdSimplex`, Section IV-B) under the same schedule condition `hsched` (where projection acts identically on simplex-valued iterates), while the stage-1 theorem `worstCaseL2SqRisk_projectedSelfConsumingEst_one_le` removes the schedule inequality on $(n_1, \alpha_1)$ unconditionally at stage $t = 1$.

---

### 4. Exponent Upper Bound $\beta \le 1$ in the Polynomial Matching Schedule (Section IV-C.1)

- **Source location**: Section IV-C.1, Claim 1 (`lines 293–296`).
- **Note**:
  Line 293 states that for $n_i = a (i + 1)^{\beta + \gamma}$ and $\alpha_i = (i + 1)^{-\gamma}$, choosing positive constants $a, \beta, \gamma$ with $a \ge k/4$ and $\gamma \le \min(1, (1 + \beta)/2)$ ensures the Theorem 2 schedule condition $n_i \alpha_i \le \sum_{j=0}^i n_j \alpha_j^2$ for every $i \ge 0$, omitting the upper bound $\beta \le 1$ (which is explicitly included in Figure 2, line 349, where $(\beta, \gamma) \in [0, 1]^2$).
- **Counterexample (`Papers.arxiv_2501_19273.not_exact_schedule_valid_of_beta_gt_one` in `SequenceBounds.lean`)**:
  At $k = 2$, $a = 1$, $\beta = 2 > 1$, and $\gamma = 1 \le \min(1, (1 + 2)/2) = 1$, stage $i = 1$ gives $n_1 \alpha_1 = 2^2 = 4 > 3 = 1^1 + 2^1 = n_0 \alpha_0^2 + n_1 \alpha_1^2$.
- **Amended formalization**:
  `exact_schedule_valid_of_beta_le_one` and `rounded_schedule_valid_of_beta_le_one` (`SequenceBounds.lean`) prove the schedule inequality for all $\beta \le 1$ (both for real-valued schedules and integer-rounded batch sizes with $a + 1/4 \le n_0$). In `Regimes.lean`, `claim_matching_bounds` and `claim_matching_oracle_gap` compose directly with Theorem 2 (`worstCaseL2SqRisk_linearSelfConsumingEst_le`) and Lemma 5 (`oracleMinimaxL2SqRisk_ge`, `oracleMinimaxL2SqRisk_le`) under `hsched` (`claim_matching_bounds_of_beta_le_one` and `claim_matching_oracle_gap_of_beta_le_one` discharge `hsched` via `rounded_schedule_valid_of_beta_le_one` whenever $\beta \le 1$ and $a + 1/4 \le n_0$), and `claim_non_matching_bounds` composes directly with Theorem 2 under `hsched`.

---

### 5. Prior KL Term $B_0$, Threshold Condition in Corollary 4, and $\ell_2^2$ Simplex Diameter in Section IV-E

- **Source location**: Section III-A, Corollary 4 (`lines 235–242`) and Section IV-E (`lines 405–421`).
- **Note**:
  1. As stated in the paper for an arbitrary $p$-dependent prior $\mathbf{Q}_p$, Corollary 4 is false because $\mathbf{Q}_{p_v}$ can reveal $p_v$: `not_replacementMinimaxL2SqRisk_ge_of_dirac` constructs a counterexample with $\mathbf{Q}_p = \delta_p$, $k = 2$, $n_1 = 1024$, and $\alpha = 1/32$, where $n_1 \alpha^2 + h(1/8) = 1 \ge 1/2 = k/4$ holds yet $r^{\ell_2^2}_{2, \{1/32, 1024\}} \le 1/2048 < 1/512$. In addition, Corollary 4 requires $k \ge 2$ and $B_0 + n_1 \alpha^2 + h(1/(4k)) \ge k/4$; when the threshold fails (even for a $p$-independent prior $\mathbf{Q}_0$), the lower bound does not hold (`not_replacementMinimaxL2SqRisk_ge_of_lt_quarter`).
  2. In Section IV-E, the trivial upper bound on $M := \sup_{t \ge 0} \bar{\sigma}_t^2$ under $\ell_2^2$ loss on $\Delta_k$ is stated as $M \le \sqrt{2}$ rather than $M \le 2$ ($\sqrt{2}$ is the $\ell_2$ Euclidean diameter of $\Delta_k$, whereas the squared $\ell_2^2$ diameter is $2$).
- **Counterexamples (`Papers.arxiv_2501_19273.not_replacementMinimaxL2SqRisk_ge_of_dirac`, `Papers.arxiv_2501_19273.not_replacementMinimaxL2SqRisk_ge_of_lt_quarter`, and `Papers.arxiv_2501_19273.l2SqLoss_dirac_eq_two` in `OracleAndReplacement.lean`)**:
  `not_replacementMinimaxL2SqRisk_ge_of_dirac` exhibits $\mathbf{Q}_p = \delta_p$ satisfying $k \ge 2$ and $n_1 \alpha^2 + h(1/8) = 1 \ge 1/2$ with $r^{\ell_2^2}_{2, \{1/32, 1024\}} \le 1/2048 < 1/512$; `not_replacementMinimaxL2SqRisk_ge_of_lt_quarter` refutes the bound when $n_1 \alpha^2 + h(1/(4k)) < k/4$ for a constant prior $\mathbf{Q}_0$; and for orthogonal Dirac simplex points $e_1, e_2 \in \Delta_k$ ($k \ge 2$), $\ell_2^2(e_1, e_2) = 2 > \sqrt{2}$.
- **Amended formalization**:
  `replacementMinimaxL2SqRisk_ge` and `replacementMinimaxL1Risk_ge` (`OracleAndReplacement.lean`) repair Corollary 4 by introducing an explicit prior KL bound `B₀ ≥ 0` via `ReplacementPriorAssouadKL hk Q B₀` and placing `B₀` in the denominator `B₀ + n₁ α² + h(1/(4k))` for $k \ge 2$ and $B_0 + n_1 \alpha^2 + h(1/(4k)) \ge k/4$ (recovering the exact paper denominator when $\mathbf{Q}$ is $p$-independent with `B₀ = 0` in `replacementMinimaxL2SqRisk_ge_of_const`). `replacement_trajectory_inf_ge` gives the general `B₀`-parametrized trajectory bound $\inf_{t \ge 1} \bar{\sigma}_t^2 \ge \frac{1}{512(B_0 + n \alpha^2 + 16 M n \alpha k^2)}$, while `replacement_trajectory_inf_ge_two` specializes to $B_0 = 0$ and uses $M \le 2$ (`l2SqLoss_le_two`) to obtain $\inf_{t \ge 1} \bar{\sigma}_t^2 \ge \frac{1}{512(1 + 32 k^2) n \alpha}$.

---

### 6. Side Conditions and Poisson–Binomial Upper-Bound Proof in Lemma 5

- **Source location**: Section III-B and Appendix C, Lemma 5 (`lines 249–254`, `580–609`).
- **Note**:
  1. Lemma 5's lower bound requires $k \ge 2$, $\alpha_0 = 1$, and $\sum_{i=0}^t n_i \alpha_i \ge k/4$ (the threshold appears only in the paper's proof, and the risk vanishes at $k = 1$).
  2. In the upper-bound proof, Appendix C treats the real-sample count $Z_t$ as a sum of $\sum_{i=0}^t n_i \alpha_i$ Bernoulli variables in Hoeffding's inequality and bounds the $\ell_2^2$ diameter by $\sqrt{2}$.
- **Amended formalization**:
  `oracleMinimaxL2SqRisk_ge` (`OracleAndReplacement.lean`) makes $k \ge 2$, $\alpha_0 = 1$, and $k/4 \le \sum_{i=0}^t n_i \alpha_i$ explicit, and `oracleMinimaxL2SqRisk_le` establishes the $2 / \sum_{i=0}^t n_i \alpha_i$ upper bound via an exact Poisson–binomial inverse-moment inequality (`integral_inv_one_add_card_filter_le_inv_sum` in `MomentBounds.lean`).

---

### 7. Schedule Condition for Theorem 2 in Proposition 1 (`prop_basic_upper_bound`)

- **Source location**: Section IV-D, Proposition 1 (`lines 365–373`).
- **Note**:
  The assumption $\alpha_i \ge l > 0$ alone does not guarantee $n_0 > 0$, $\alpha_0 = 1$, or Theorem 2's schedule condition $n_i \alpha_i \le \sum_{j=0}^i n_j \alpha_j^2$ needed for the unprojected linear estimator.
- **Formalization**:
  `prop_basic_upper_bound` (`Regimes.lean`) takes Theorem 2's hypotheses ($n_0 > 0$, $\alpha_0 = 1$, $\alpha_i \in [0, 1]$, and `hsched : n_i α_i ≤ ∑_{j ≤ i} n_j α_j^2`) together with $0 < l \le \alpha_i$ and composes directly with `worstCaseL2SqRisk_linearSelfConsumingEst_le` (`UpperBounds.lean`) to prove `minimaxL2SqRisk n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) ≤ ((1 - 1 / k) / l) / ∑_{i ≤ t} n_i α_i`.

## Source & Attribution

- **Title**: *Model Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation*
- **Author(s)**: Millen Kanabar, Michael Gastpar
- **Copyright**: Copyright © 2026 Millen Kanabar, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19273v4 (`arXiv:2501.19273v4`); DOI: https://doi.org/10.1109/tit.2025.3649611; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, regime analyses, and sharpness counterexamples are formalized in `namespace Papers.arxiv_2501_19273` over canonical simplex carriers (`Convexity.StdSimplex ℝ≥0 (Fin k)`), categorical laws (`TauCeti.Probability.categoricalMeasure`), and Kullback–Leibler divergence (`InformationTheory.klDiv`), and are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Minor statement clarifications and exact threshold conditions are documented with compiling Lean 4 counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2501_19273/Defs.lean) | Uniform and convex-mixture simplex operations, batch empirical distributions and moments, $\ell_2^2$ and $\ell_1$ losses, `SampleHistory`, `selfConsumingStepKernel`, `selfConsumingMeasure` (Definition 1), KL chain rule, minimax risks $r^{\ell_2^2}_{t,k}, r^{\ell_1}_{t,k}$ (Definition 2), and cumulative error terms $g_i(\epsilon), h_t(\epsilon)$ (Definition 3) with Chebyshev bounds. |
| [`MomentBounds.lean`](Papers/arxiv_2501_19273/MomentBounds.lean) | Threshold inverse-moment inequality (Lemma 8), uncorrelated unbiased linear-combination MSE identity (Lemma 10), Poisson–binomial inverse-moment bounds, categorical $\chi^2$ KL perturbation bounds, and Euclidean ($\ell_2$) simplex metric projection `projectToStdSimplex`. |
| [`SequenceBounds.lean`](Papers/arxiv_2501_19273/SequenceBounds.lean) | Recursive inverse square-root prefix-sum inequality (Lemma 12), telescopic quadratic prefix bound, finite power-sum upper and lower bounds, and polynomial schedule validity for $\beta \le 1$ (plus $\beta > 1$ counterexample). |
| [`Assouad.lean`](Papers/arxiv_2501_19273/Assouad.lean) | Assouad binary hypercube simplex family $\{p_v : v \in \{+1, -1\}^{\lfloor k/2 \rfloor}\}$ and general measure-family Assouad–Pinsker lower bounds (Lemma 7). |
| [`LowerBounds.lean`](Papers/arxiv_2501_19273/LowerBounds.lean) | Self-consuming KL perturbation bound, minimax $\ell_2^2$ and $\ell_1$ lower bounds (Theorem 1), small-sample $1/(128 k)$ bound, and $k = 1$ sharpness disproofs. |
| [`UpperBounds.lean`](Papers/arxiv_2501_19273/UpperBounds.lean) | Conditionally unbiased debiased estimator (Lemma 9), one-step variance combination (Lemma 11), order-optimal sequential estimator and Euclidean-projected variant (Theorem 2), and unprocessed accumulated empirical estimator bound (Corollary 3). |
| [`OracleAndReplacement.lean`](Papers/arxiv_2501_19273/OracleAndReplacement.lean) | Oracle-assisted sample history and minimax $\ell_2^2$ bounds $\frac{1/512}{\sum n_i \alpha_i} \le r^{\ell_2^2,\mathrm{oracle}}_{t,k} \le \frac{2}{\sum n_i \alpha_i}$ (Lemma 5), data-replacement minimax lower bounds (Corollary 4), and multi-stage data-replacement recursion (Section IV-E). |
| [`Regimes.lean`](Papers/arxiv_2501_19273/Regimes.lean) | Constant-mixing regime (Proposition 1), matching decay regime (Proposition 2), fast-decay inductive regime (Proposition 3 & Appendix D), polynomial examples (Claims 1–2 & Figure 2), boundary regimes (Table 1), and joint intended-domain non-vacuity witness. |
