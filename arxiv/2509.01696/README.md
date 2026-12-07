# Classification of Discrete-Time Queues (`arXiv:2509.01696v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Muhammad El-Taha, *Classification of Discrete-Time Queues* (`arXiv:2509.01696v1`, 2025). Every definition, lemma, proposition, theorem, corollary, table classification, remark computation, and application in the paper (`Classification-DTQ-Aug25.TEX`) is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

## Formalization Notes

The notes below record four statement and proof-formula discrepancies encountered while formalizing Muhammad El-Taha, *Classification of Discrete-Time Queues* (`arXiv:2509.01696v1`, `Classification-DTQ-Aug25.TEX`) in Lean 4 under standard Lean axioms. For each item below, the formalization models the verbatim expression from `arXiv:2509.01696v1`, establishes a concrete counterexample on canonical carriers satisfying all standing paper assumptions, and proves the amended statement.

---

### 1. Super-Coherent State-$1$ Service Completion Parameter in Subsection 5.1 (Theorem 5.1)

- **Compiled location**: `Classification-DTQ-Aug25.TEX`, Subsection 5.1, line 801 and Theorem 5.1 (Equation (20), line 822) in `arXiv:2509.01696v1`.
- **Statement in `arXiv:2509.01696v1`**: For the super-coherent `B/Geom/1` queue with Bernoulli arrival parameter $\alpha$ and geometric service parameter $\beta$ ($0 < \alpha < \beta < 1$), line 801 writes $\beta(1) = \frac{\beta(1 - \alpha)}{1 + \beta}$ alongside $\beta(0) = 0$ and $\beta(n) = \beta$ for $n \ge 2$. Substituting this $\beta(1)$ into the generalized birth–death ratio $\gamma(j) = \frac{\alpha(j)(1 - \beta(j))}{\beta(j + 1)(1 - \alpha(j + 1))}$ (Equation (17), line 783) introduces a duplicate $(1 - \alpha)$ factor and yields the ratios printed on line 822 of Theorem 5.1:
  $$
  \gamma(0) = \frac{\alpha(1 + \beta)}{\beta(1 - \alpha)^2}, \qquad
  \gamma(1) = \frac{\alpha(1 + \alpha\beta)}{\beta(1 - \alpha)(1 + \beta)}.
  $$
- **Discrepancy & formal counterexample**: Under the standing subcritical assumptions $0 < \alpha < \beta < 1$, the stationary distribution determined by $\beta(1) = \frac{\beta(1 - \alpha)}{1 + \beta}$ does not agree with the super-coherent `B/Geom/1` stationary distribution of Theorem 5.2(iii) (Equation (23), lines 851–857) or with the super-coherent Little's law identity $L = \alpha(W + 1)$ of Theorem 4.2(iii) (Equation (15)). For $\alpha = 1/4$ and $\beta = 1/2$ ($\rho = 1/2$, $W = (1 - \alpha)/(\beta - \alpha) = 3$), the verbatim ratios are $\gamma(0) = 4/3$, $\gamma(1) = 1/2$, and $\gamma = 1/3$, giving stationary empty probability $\pi(0) = 3/10 \ne 3/8 = (1 - \alpha)(1 - \rho)$ and stationary mean queue length $L = 23/20 \ne 1 = \alpha(W + 1)$. Moreover, across the entire open parameter region $0 < \alpha < \beta < 1$, the verbatim $\beta(1)$ yields $\pi(0) < (1 - \alpha)(1 - \alpha/\beta)$. See `Papers.arxiv_2509_01696.paperSuperCoherentService`, `Papers.arxiv_2509_01696.erratum_theorem_5_1_superCoherent_counterexample`, and `Papers.arxiv_2509_01696.paperSuperCoherentService_zero_lt` in `Papers/arxiv_2509_01696/BirthDeathClassification.lean`.
- **Formalization**: Because $(1 - \alpha(1)) = 1 - \alpha$ already appears in the denominator of $\gamma(0)$ in Equation (17), the super-coherent state-$1$ service completion parameter is $\beta(1) = \frac{\beta}{1 + \beta}$, which produces
  $$
  \gamma(0) = \frac{\alpha(1 + \beta)}{\beta(1 - \alpha)}, \qquad
  \gamma(1) = \frac{\alpha}{\beta(1 - \alpha)(1 + \beta)}.
  $$
  With this $\beta(1)$, Theorem 5.1 directly specializes to Theorem 5.2(iii) (Equation (23)) and satisfies $L = \alpha(W + 1)$ identically (`Papers.arxiv_2509_01696.bGeomService`, `Papers.arxiv_2509_01696.theorem_5_1_bGeom1_all_classes`, `Papers.arxiv_2509_01696.bGeom1_superCoherent_stationary`).

---

### 2. General Stationary Mean Queue-Length Formula in Subsection 5.1

- **Compiled location**: `Classification-DTQ-Aug25.TEX`, Subsection 5.1, unnumbered displayed equation immediately following Theorem 5.1 (lines 827–830) in `arXiv:2509.01696v1`.
- **Statement in `arXiv:2509.01696v1`**: Computing $L = \sum_{n=0}^\infty n \pi(n)$ from Theorem 5.1, lines 828–829 display (along with a stray LaTeX superscript `^` on `\gamma^` in the denominator)
  $$
  L = \frac{[\gamma(0)\gamma(1 - \gamma)^2 + \gamma(0)\gamma(1)(1 - \gamma(1 - \gamma)^2)](1 - \gamma)}{\gamma(1 - \gamma)^2 [1 - \gamma + \gamma(0) - \gamma(0)\gamma + \gamma(0)\gamma(1)]}.
  $$
- **Discrepancy & formal counterexample**: Summing the tail $\sum_{n=2}^\infty n \gamma^{n-2} = \frac{2 - \gamma}{(1 - \gamma)^2} = \frac{1 - (1 - \gamma)^2}{\gamma(1 - \gamma)^2}$ requires $1 - (1 - \gamma)^2$ rather than $1 - \gamma(1 - \gamma)^2$ in the numerator. On the sub-coherent `B/Geom/1` queue with $\alpha = 1/3$ and $\beta = 1/2$, all three step ratios equal $\gamma(0) = \gamma(1) = \gamma = 1/2$, so $\pi(n) = (1/2)^{n+1}$ has exact mean $L = \frac{\gamma}{1 - \gamma} = 1$, whereas the expression with $1 - \gamma(1 - \gamma)^2$ evaluates to $9/8 \ne 1$. See `Papers.arxiv_2509_01696.paperTwoThresholdMean` and `Papers.arxiv_2509_01696.erratum_section_5_1_mean_formula_counterexample` in `Papers/arxiv_2509_01696/BirthDeathClassification.lean`.
- **Formalization**: Replacing $1 - \gamma(1 - \gamma)^2$ by $1 - (1 - \gamma)^2 = \gamma(2 - \gamma)$ and canceling the common factor $\gamma(1 - \gamma)$ gives the closed-form identity
  $$
  L = \frac{\gamma(0)(1 - \gamma)^2 + \gamma(0)\gamma(1)(2 - \gamma)}{(1 - \gamma)[1 - \gamma + \gamma(0) - \gamma(0)\gamma + \gamma(0)\gamma(1)]},
  $$
  which holds for all $\gamma(0), \gamma(1) \ge 0$ and $0 \le \gamma < 1$ (including $\gamma = 0$, where $\beta = 1$) and specializes cleanly across all three coherence classes (`Papers.arxiv_2509_01696.bGeom1_general_mean_queue_length`, `ProbabilityTheory.tsum_twoThresholdBDStationary_mean`).

---

### 3. Unshifted Service-Index Expression in the Proof of Corollary 7.5 (Subsection 7.2)

- **Compiled location**: `Classification-DTQ-Aug25.TEX`, Subsection 7.2, Proof of Corollary 7.5, displayed definition of $f_k(u(\tau))$ (lines 1446–1455) in `arXiv:2509.01696v1`.
- **Statement in `arXiv:2509.01696v1`**: To verify cost coherence $\sum_{\tau=1}^\infty f_k(u(\tau)) = G_k$ for all 17 coherent regimes, the displayed definition in the proof of Corollary 7.5 sets
  $$
  f_k(u(\tau)) = S_k \mathbf{1}\{A'_k < u(\tau) \le (A_k + W^q_k)'\}
    + (S_k - (\tau - A_k - W^q_k)) \mathbf{1}\{(A_k + W^q_k)' < u(\tau) \le (A_k + W^q_k + S_k)'\}.
  $$
- **Discrepancy & formal counterexample**: While the 8 right-endpoint coherent regimes (`windowMode sr ep = .coherentRight`) select $\tau \in \{A_k + W^q_k + 1, \dots, A_k + W^q_k + S_k\}$ and sum $(S_k - (\tau - A_k - W^q_k))$ to $\frac{S_k(S_k - 1)}{2}$, the 9 left-shifted coherent regimes (`windowMode sr ep = .coherentLeft`, such as `(.lasIA, .randomObserver)`) satisfy $(A_k + W^q_k)' < u(\tau) \le (A_k + W^q_k + S_k)' \iff A_k + W^q_k \le \tau < A_k + W^q_k + S_k$. Because the linear term $\tau - A_k - W^q_k$ is not shifted accordingly, summing the verbatim $f_k(u(\tau))$ over $\tau \ge 1$ on any `coherentLeft` regime yields $G_k + S_k$ rather than $G_k$. In particular, for the deterministic single-server FIFO trajectory $A_k = 2k + 1$, $S_k = 1$, $W^q_k = 0$ ($k \ge 0$) observed under the coherent regime `(.lasIA, .randomObserver)` ($\lambda = 1/2$, $E[S] = E[S^2] = 1$, $\rho = 1/2 < 1$, $E[W^q] = E[V(A_k)] = E[V] = 0$), cost coherence fails and the time-average system cost rate of the verbatim $f_k(u(\tau))$ converges to $1/2 \ne 0 = \lambda E[S] E[W^q] + \lambda (E[S^2] - E[S])/2$. See `Papers.arxiv_2509_01696.paperObservedRemainingWork`, `Papers.arxiv_2509_01696.paperObservedRemainingWork_sum_dichotomy`, and `Papers.arxiv_2509_01696.erratum_corollary_7_5_counterexample` in `Papers/arxiv_2509_01696/WorkloadPollaczekKhinchine.lean`.
- **Formalization**: Replacing the unshifted offset $\tau - A_k - W^q_k$ inside the scheduled service window by the cumulative count of observed service epochs in $\{0, \dots, \tau\}$ (`Papers.arxiv_2509_01696.observedRemainingWork`) evaluates to $f_k(\tau)$ on all 8 `coherentRight` regimes and to $f_k(\tau + 1)$ on all 9 `coherentLeft` regimes, satisfying Condition L2, cost coherence $\sum_{\tau=1}^\infty f_k(u(\tau)) = G_k$, and the workload and Pollaczek–Khinchine formulas of Corollary 7.5 across all 17 coherent regimes (`Papers.arxiv_2509_01696.corollary_7_5_coherent_workload_repaired`).

---

### 4. Slot-Boundary Index Set in Equation (4) and the Proof of Lemma 8.2

- **Compiled location**: `Classification-DTQ-Aug25.TEX`, Section 4, Equation (4) (line 634) and Section 8 (Appendix), Proof of Lemma 8.2 (lines 1507–1512) in `arXiv:2509.01696v1`.
- **Statement in `arXiv:2509.01696v1`**: With cumulative counts $A(\tau) = \#\{k : A_k \le \tau\}$ and $D(\tau) = \#\{k : D_k \le \tau\}$, line 634 writes $L(\tau) := \#\{k : A_k < \tau \le D_k\} = A(\tau) - D(\tau)$, and lines 1507–1512 write the three finite-horizon identities
  $$
  \sum_{j=1}^\tau L(j) = \sum_{k: A_k \le \tau} W_k - \sum_{k: A_k < \tau \le D_k} (D_k - \tau), \qquad
  \sum_{j=1}^\tau L(j) = \sum_{k: D_k \le \tau} W_k + \sum_{k: A_k < \tau \le D_k} (\tau - A_k),
  $$
  $$
  \sum_{k: A_k < \tau \le D_k} W_k = \sum_{k: A_k \le \tau} W_k - \sum_{k: D_k \le \tau} W_k.
  $$
- **Discrepancy & formal counterexample**: Because $\{k : A_k \le \tau\} \setminus \{k : D_k \le \tau\} = \{k : A_k \le \tau < D_k\}$, the difference $A(\tau) - D(\tau)$ and the active-customer remainder sums in Lemma 8.2's proof range over the left-closed, right-open index set $\{k : A_k \le \tau < D_k\}$ (`ProbabilityTheory.discreteLeftQueueSet A D τ`) rather than $\{k : A_k < \tau \le D_k\}$ (`ProbabilityTheory.discreteQueueSet A D τ`) whenever an arrival or departure occurs at slot boundary $\tau$. On Section 4's periodic 3-customer trajectory $A = (1, 2, 5, \dots)$, $D = (4, 5, 7, \dots)$ (`busyPeriodExampleArrival`, `busyPeriodExampleDeparture`), at $\tau = 1$ we have $L(1) = 0 \ne 1 = A(1) - D(1)$, $\sum_{j=1}^1 L(j) = 0 \ne 3 = \sum_{A_k \le 1} W_k - \sum_{A_k < 1 \le D_k} (D_k - 1)$, and $\sum_{A_k < 1 \le D_k} W_k = 0 \ne 3 = \sum_{A_k \le 1} W_k - \sum_{D_k \le 1} W_k$; and at $\tau = 4$ we have $\sum_{j=1}^4 L(j) = 5 \ne 8 = \sum_{D_k \le 4} W_k + \sum_{A_k < 4 \le D_k} (4 - A_k)$. See `Papers.arxiv_2509_01696.erratum_lemma_8_2_finite_horizon_counterexample` in `Papers/arxiv_2509_01696/DiscreteLittleLaw.lean`.
- **Formalization**: Summing the active-customer remainders over `ProbabilityTheory.discreteLeftQueueSet A D τ` ($\{k : A_k \le \tau < D_k\}$) makes all three finite-horizon equalities exact for every $\tau \ge 0$ (`Papers.arxiv_2509_01696.lemma_8_2_finite_horizon_equalities`, together with the exact slot-boundary conservation law `Papers.arxiv_2509_01696.discreteQueueLength_add_arrivals_eq_sub_add_departures`), and since every summand $D_k - \tau > 0$ and $\tau - A_k \ge 0$ on $\{k : A_k \le \tau < D_k\}$, the basic inequality of Lemma 8.2 (`Papers.arxiv_2509_01696.lemma_8_2_basic_inequality`) and Theorem 4.1 (`Papers.arxiv_2509_01696.theorem_4_1_discrete_little_law`) hold unaltered.

## Source & Attribution

- **Title**: *Classification of Discrete-Time Queues*
- **Author(s)**: Muhammad El-Taha
- **Copyright**: Copyright © 2025 Muhammad El-Taha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01696 (`arXiv:2509.01696v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

Discrete-time queueing models depend sensitively on how arrivals, service starts, departures, and observer epochs are ordered within each slot $(\tau - 1, \tau]$. El-Taha (`arXiv:2509.01696v1`) classifies all $5 \times 6 = 30$ combinations of five scheduling rules (`EAS`, `LAS-IA`, `LAS-DA`, `LA-AF`, `LA-DF`) and six observation epochs (random observer, outside observer, potential pre-arrival, potential post-arrival, potential pre-departure, potential post-departure) into three equivalence classes—17 **coherent**, 8 **sub-coherent**, and 5 **super-coherent** regimes—and establishes universal sample-path and birth–death laws across each class.

### Reusable Queueing Foundations (`PaperLib/Probability/Queueing/`)

- `PaperLib.Probability.Queueing.SamplePathLittle` — Canonical discrete-time sample-path queueing primitives in `namespace ProbabilityTheory`: arrival/departure counting (`discreteEventSet`, `discreteEventCount`), right-closed and left-closed queue lengths (`discreteQueueLength`, `discreteLeftQueueLength`), customer sojourn times (`discreteSojournTime`), reciprocal event-rate duality, finite-horizon queue-sojourn conservation, and discrete-time $H = \lambda G$ (`discreteSystemCostRate`, `discreteCustomerCost`, `HasFiniteCostWindow`, `tendsto_discreteSystemCostRate_cesaro`, `tendsto_cost_cesaro_half_without_finite_window`).
- `PaperLib.Probability.Queueing.DiscreteBirthDeath` — State-dependent discrete-time birth–death transition probabilities, `PMF`, and Markov kernel (`discreteBDTransition`, `discreteBDPMF`, `discreteBDKernel`) on `ℕ`, cut-balance equivalence with detailed balance and global balance, product-form stationary distribution (`discreteBDStationary`, `discreteBDStationaryPMF`, `discreteBDStationaryMeasure`), kernel invariance, reversibility, global-balance uniqueness, and closed-form two-threshold geometric-tail laws (`twoThresholdBDStationary`, `tsum_twoThresholdBDStationary_mean`).

### Paper Modules (`Papers/arxiv_2509_01696/`, `namespace Papers.arxiv_2509_01696`)

- `Papers/arxiv_2509_01696.lean` — Top-level umbrella module re-exporting all five paper modules.
- `Papers/arxiv_2509_01696/SchedulingCoherence.lean` — **Sections 2 & 3**:
  - Sub-slot scheduling rules (`SchedulingRule`: `eas`, `lasIA`, `lasDA`, `laAF`, `laDF`), observation epochs (`ObservationEpoch`), Table 1 sub-slot offsets (`epochMark`, `table_epoch_values`), and scheduled arrival/service-start/departure timestamps (`scheduledArrival`, `scheduledServiceStart`, `scheduledDeparture`).
  - Complete 30-cell classification (`CoherenceClass`, `WindowMode`, `classifyRegime`, `table_coh_classification`) with cardinality counts $17 + 8 + 5 = 30$ (`card_coherent_regimes`, `table_count_actual_waiting_times`) and equivalence between sub-slot intervals and integer slot predicates under both canonical offsets and arbitrary sub-slot tolerances (`InSubSlotWindow`, `scheduled_iff_of_subslot_bounds`).
  - `B/Geom/1` motivating discrepancy (`posGeomPMF`, `bGeom1_motivation_discrepancy`), Remark 3.1 (`remark_3_1_randomObserver_finite_window`), observed sojourn shifts $W^o_k \in \{W_k, W_k - 1, W_k + 1\}$ (`lemma_3_2_observed_sojourn_shift`), waiting-time CDF invariance (`lemma_3_1_wt_cdf_invariant`, `cdf_observedSojournTime_eq_of_same_class`), actual event-epoch coherence (`corollary_3_3_actual_event_epochs`), pre-arrival queue-length CDF invariance (`cdf_preArrival_observedQueueLength_eq_of_coherent`), Examples 1–3 (`example1_unit_service_slot_edges`, `example2_infinite_server_waiting_time`, `example3_two_arrival_busy_period`), coherent service-time invariance (`observedServiceTime_eq_of_coherent`, `mean_sojourn_eq_queue_add_service_of_coherent`), and regenerative cycle-ratio stationary distribution equivalence (`coherent_cycle_state_visits_eq`, `coherent_stationary_dist_eq_cycle_ratio`).
- `Papers/arxiv_2509_01696/DiscreteLittleLaw.lean` — **Sections 4 & 8**:
  - FIFO departure-set characterization (`fifo_departure_set_eq_range`) vs. overtaking (`exists_non_fifo_departure_set_ne_range`), slot-recursion identities (`discreteQueueLength_add_arrivals_eq_sub_add_departures`, `discreteQueueLength_and_sojourn_indicator_identities`), rate-duality Lemma 8.1 (`lemma_8_1_rate_duality`, `lemma_8_1_rate_duality_ennreal`), and finite-horizon sandwich Lemma 8.2 (`lemma_8_2_finite_horizon_equalities`, `erratum_lemma_8_2_finite_horizon_counterexample`, `lemma_8_2_basic_inequality`).
  - Discrete-time Little's law $L = \lambda W$ (`theorem_4_1_discrete_little_law`), the 3-customer endpoint-convention benchmark of Section 4 (`section_4_busy_period_example`), scheduled-observation Little's law trichotomy across all 30 regimes (`theorem_4_2_scheduled_little_law`), and the `EAS` outside-observer minus random-observer identity (`eas_outside_sub_random_eq_rate`).
- `Papers/arxiv_2509_01696/BirthDeathClassification.lean` — **Section 5**:
  - Epoch-independent generalized birth–death balance, product-form stationary distribution, and Markov-kernel uniqueness (`generalized_birth_death_epoch_balance`, `generalized_birth_death_product_solution`, `generalized_birth_death_kernel_uniqueness`).
  - Two-threshold `B/Geom/1` stationary distributions and mean queue lengths across all three classes (`theorem_5_1_bGeom1_all_classes`, `bGeom1_general_mean_queue_length`, `theorem_5_2_bGeom1_three_classes`), regime invariance (`bGeomRegimeStationary_eq_of_same_class`, `bGeom1_eas_laDF_preArrival_eq_subCoherent`), unified coherent/sub-coherent one-threshold formulas (`bGeomOneThreshold_stationary`, `bGeomOneThreshold_mean_queue_length`, `bGeomOneThreshold_occupancy_probabilities`), and server utilization vs. positive-occupancy comparison (`bGeomOneThreshold_server_utilization_remark`, `bGeom1_subCoherent_idle_strict_gt`).
- `Papers/arxiv_2509_01696/BusyPeriodInvariants.lean` — **Section 6**:
  - Multi-server busy-server fraction and queue decomposition $L = L_q + B$ (`lemma_6_1_multiserver_busy_fraction_departures`, `lemma_6_1_coherent_busy_servers_and_queue_split`), single-server utilization $U = \lambda E[S]$ and coherent idle probability $\pi(0) = 1 - \rho$ (`corollary_6_2_single_server_utilization`, `corollary_6_3_coherent_idle_prob`), FCFS work conservation (`fcfs_single_server_work_conserving`), and Table 4 `B/Geom/1` non-empty probabilities (`table_4_bGeom1_nonempty_prob`, `bGeom1_incoherent_utilization_identities`).
  - Coherent invariance of busy, idle, and cycle durations and cycle arrival counts (`lemma_6_4_coherent_busy_period_invariance`), sample-path busy-period mean relations (`theorem_6_5_busy_period_means`), and Applications 1–3: `B/G/1` (`application_1_bG1_busy_period`), finite-population `B/Geom/1//N` (`application_2_finite_pop_bGeom1N`), and `G/Geo/1` with Hunter's PGF fixed point $\sigma^\ast \in (0, 1)$ (`existsUnique_gGeo1_hunter_root`, `gGeo1_hunter_sigma_star_bounds`, `application_3_gGeo1_hunter`).
- `Papers/arxiv_2509_01696/WorkloadPollaczekKhinchine.lean` — **Section 7**:
  - Discrete-time $H = \lambda G$ (`sojournCostKernel`, `eq_hlgbasic_sandwich`, `theorem_7_1_discrete_h_eq_lambda_g`), multi-server workload and customer work cost $G_k = S_k W^q_k + (S_k^2 - S_k)/2$ (`actualRemainingWork`, `actualWorkload`, `corollary_7_2_multiserver_workload`), single-server FIFO Lindley recursion bridged to `ProbabilityTheory.lindleyWait` and `fcfsDepartureTime` (`lindleyWaitingTime`, `lindleyWaitingTime_eq_lindleyWait`, `fcfsDepartureTime_eq_add_lindleyWaitingTime`, `actualWorkload_arrival_eq_lindleyWaitingTime`), and Pollaczek–Khinchine formula (`corollary_7_3_pollaczek_khinchine`).
  - Coherent cost-rate extension (`ScheduledCostWindow`, `IsCostCoherent`, `corollary_7_4_coherent_h_eq_lambda_g`, `observedRemainingWork`, `corollary_7_5_coherent_workload_repaired`), Remark (i) on coherent `B/Geom/1` waiting times (`remark_7_6_bGeom1_pk_waiting_times`), and Remark (ii) on the unit-service batch equivalence (`remark_7_7_unit_service_batch_workload`).
