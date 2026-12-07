# Efficient Stochastic Simulation of Gene Regulatory Networks Using Hybrid Models of Transcriptional Bursting (`arXiv:2507.01922v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical model, exact thinning simulation algorithm, Dyson expansion, Markov transition semigroup, and infinitesimal generator identification in:

> Mathilde Gaillard, Ulysse Herbach, *Efficient stochastic simulation of gene regulatory networks using hybrid models of transcriptional bursting*, `arXiv:2507.01922v3` ([https://arxiv.org/abs/2507.01922](https://arxiv.org/abs/2507.01922)), DOI: [10.1007/978-3-032-01436-8_7](https://doi.org/10.1007/978-3-032-01436-8_7).

## Scope & Formalized Results

All mathematical definitions, equations, algorithmic constructions, and Theorem 1 from `article.tex` (`arXiv:2507.01922v3`) are formalized under standard Lean axioms:

1. **Bursty PDMP Model & Analytical Flow (Sections 2–3, Equations (3), (5)–(6))**:
   - State space `GeneState n := (Fin n → ℝ≥0) × (Fin n → ℝ≥0)` of mRNA levels $y \in \mathbb{R}_+^n$ and protein levels $z \in \mathbb{R}_+^n$.
   - Network parameters and regularity (`BurstyGeneNetwork n`), including distinct degradation rates $d_{0,i} \neq d_{1,i}$, continuous nonnegative burst rates $k_{\mathrm{on},i}(z)$, and uniform Poisson thinning bound $\sum_{i=1}^n k_{\mathrm{on},i}(z) \le \lambda$.
   - Closed-form deterministic ODE flow $\varphi(y, z, t) = (\varphi_{\mathrm{M}}(y, z, t), \varphi_{\mathrm{P}}(y, z, t))$ (`flowM`, `flowP`, `flow`), ODE derivative verification (`hasDerivAt_flowM_real`, `hasDerivAt_flowP_real`), semigroup flow law (`flow_zero`, `flow_add`), global spatial Lipschitz continuity (`lipschitzWith_flow`), and cocompactness (`flowCocompactMap`).
   - Waiting-time survival law $\mathbb{P}_{y,z}(T_1 > t) = \exp(-\int_0^t \sum_{i=1}^n k_{\mathrm{on},i}(\varphi_{\mathrm{P}}(y, z, \tau))\,d\tau)$ (`waitingTimeSurvival`) and thinning selection probabilities (`jumpProb`, `sum_jumpProb_eq_one`).

2. **Koopman, Jump, and Transition Operators on $C_0(\mathbb{R}_+^n \times \mathbb{R}_+^n, \mathbb{R})$ (Section 5)**:
   - Deterministic Koopman contraction semigroup $K_t f(y, z) = f(\varphi(y, z, t))$ (`koopmanOp`) with strong continuity at $t = 0$ (`tendsto_koopmanOp_zero`).
   - Exponentially distributed mRNA burst expectation (`burstAvg`), thinned jump contraction $J$ (`jumpOp`, `jumpFun_eq_generator_form`), and embedded Markov chain transition contraction $P f(y, z) = \int_0^\infty K_s J f(y, z) \lambda e^{-\lambda s}\,ds$ (`transitionOp`, `transitionFun_eq_integral_Ioi`).

3. **Exact Thinning Simulation Algorithm, Multi-Step Chain & Waiting-Time Survival (Algorithm 1, Equations (6)–(8), Sections 3 & 5)**:
   - Measure-theoretic probability space (`simMeasure n`) for i.i.d. unit exponential clocks, uniform thinning variables, and independent exponential burst amplitudes.
   - Single-step and multi-step transition identities $\mathbb{E}_{y,z}[f(Y_1, Z_1)] = P f(y, z)$ (`integral_stepState_eq_transitionOp`, `integral_chainState_one`) and $\mathbb{E}_{y,z}[f(Y_{k+1}, Z_{k+1})] = \mathbb{E}_{y,z}[P f(Y_k, Z_k)] = (P^{k+1} f)(y, z)$ (`integral_chainState_succ`, `integral_chainState_eq_pow_transitionOp`).
   - Probabilistic verification of the waiting-time survival law (Equation (6)) under `simMeasure n`: $\mathbb{P}_{y,z}(\text{no true jump in } [0, t]) = \exp(-\int_0^t \sum_{i=1}^n k_{\mathrm{on},i}(\varphi_{\mathrm{P}}(y, z, \tau))\,d\tau)$ (`measure_noTrueJumpUpTo_and_poissonCount`, `measure_noTrueJumpUpTo_eq_waitingTimeSurvival`).
   - Recursive implementation of Algorithm 1 (`algo1Loop`, `simulateAlgo1`) and almost-sure equivalence with the continuous-time PDMP process $(Y(t), Z(t))_{t \ge 0}$ (`pdmpState`, `ae_simulateAlgo1_eq_pdmpState`).

4. **Dyson Series, Transition Semigroup, and Theorem 1 (Sections 2 & 5, Equations (4), (9)–(10), Theorem 1)**:
   - Iterated jump-flow operators $Q_m(t)$ (`iteratedJumpOp`), Poisson norm estimates $\|Q_m(t)\| \le e^{-\lambda t} (\lambda t)^m / m!$ (`norm_iteratedJumpOp_le`), and conditioning identity $\mathbb{E}_{y,z}[\mathbf{1}_{\{N(t) = m\}} f(Y(t), Z(t))] = Q_m(t) f(y, z)$ (`integral_indicator_poissonCount_pdmpState`).
   - Convergent transition semigroup $T(t) = \sum_{m=0}^\infty Q_m(t)$ (`semigroupOp`), probabilistic representation $T(t) f(y, z) = \mathbb{E}_{y,z}[f(Y(t), Z(t))]$ (`integral_pdmpState_eq_semigroupOp`), first-order jump expansion (`semigroupOp_first_order`), remainder bound $\|R(t)\| \le 1 - e^{-\lambda t}(1 + \lambda t) = o(t)$ (`norm_semigroupRemainder_le`, `tendsto_norm_semigroupRemainder_div`), Dyson convolution law (`iteratedJumpOp_add`), and contraction/strong-continuity packaging (`koopmanContractionSemigroup`, `pdmpContractionSemigroup`, `pdmpSemigroup`).
   - Infinitesimal generator $L$ (`burstyGenerator`, `burstyGenerator_apply`), extension-independence of boundary derivatives (`fderiv_eq_of_eq_on_toRealState`, `burstyGenerator_congr_ext`), compactly supported $C^1$ inclusion (`isSmoothTestFun_of_hasCompactSupport`), exact full-domain generator characterization $D(\mathcal{A}) = D(\mathcal{A}_{\mathrm{Koopman}})$ with $\mathcal{A} f = \mathcal{A}_{\mathrm{Koopman}} f + \lambda (J f - f)$ (`tendsto_semigroupOp_quot_iff_koopman`, `pdmpSemigroup_domain_eq_koopmanSemigroup_domain`, `pdmpSemigroup_generator_eq_koopman_add`), Theorem 1 identification $\mathcal{A} f = L f$ (`mem_pdmpSemigroup_domain_of_isSmoothTestFun`, `pdmpSemigroup_generator_eq`), uniqueness of the $C_0$-semigroup from its generator (`pdmpSemigroup_eq_of_generator_eq`), and non-vacuity witness on the two-gene toggle switch network (`toggleSwitchNetwork`, `toggleSwitch_generator_witness`).

Section 4 discusses biological regimes, runtime comparisons from the literature, and an illustrative two-gene toggle switch trajectory (Figure 4, `article.tex`, line 231); the two-gene toggle switch parameter set from Figure 4 is formalized as `toggleSwitchNetwork`.

## Module Map

| File | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2507_01922.lean`](Papers/arxiv_2507_01922/) | Umbrella export | Re-exports all modules in `Papers.arxiv_2507_01922` |
| [`Model.lean`](Papers/arxiv_2507_01922/Model.lean) | Sections 2–4 (Equations (3), (5), (6), Figure 4) | `GeneState`, `BurstyGeneNetwork`, `flowM`, `flowP`, `flow`, `hasDerivAt_flowM_real`, `hasDerivAt_flowP_real`, `lipschitzWith_flow`, `waitingTimeSurvival`, `jumpProb`, `toggleSwitchNetwork` |
| [`Operators.lean`](Papers/arxiv_2507_01922/Operators.lean) | Section 5 (Koopman, jump, and transition operators) | `koopmanOp`, `tendsto_koopmanOp_zero`, `burstAvg`, `jumpOp`, `jumpFun_eq_generator_form`, `transitionOp`, `transitionFun_eq_integral_Ioi` |
| [`Simulation.lean`](Papers/arxiv_2507_01922/Simulation.lean) | Sections 3 & 5 (Algorithm 1, Equations (7)–(8)) | `simMeasure`, `stepState`, `integral_stepState_eq_transitionOp`, `chainState`, `pdmpState`, `simulateAlgo1`, `ae_simulateAlgo1_eq_pdmpState` |
| [`WaitingTime.lean`](Papers/arxiv_2507_01922/WaitingTime.lean) | Sections 3 & 5 (Equation (6), multi-step chain) | `integral_chainState_one`, `integral_chainState_succ`, `integral_chainState_eq_pow_transitionOp`, `noTrueJumpUpTo`, `measure_noTrueJumpUpTo_eq_waitingTimeSurvival`, `erratum_postJump_index_counterexample`, `erratum_interArrival_index_counterexample` |
| [`Dyson.lean`](Papers/arxiv_2507_01922/Dyson.lean) | Section 5 (Equation (9)) | `iteratedJumpOp`, `norm_iteratedJumpOp_le`, `integral_indicator_poissonCount_pdmpState` |
| [`Semigroup.lean`](Papers/arxiv_2507_01922/Semigroup.lean) | Section 5 (Equations (9)–(10)) | `semigroupOp`, `integral_pdmpState_eq_semigroupOp`, `semigroupOp_first_order`, `norm_semigroupRemainder_le`, `tendsto_norm_semigroupRemainder_div`, `semigroupOp_add`, `tendsto_semigroupOp_zero`, `koopmanContractionSemigroup`, `pdmpContractionSemigroup`, `pdmpSemigroup` |
| [`Generator.lean`](Papers/arxiv_2507_01922/Generator.lean) | Sections 2 & 5 (Equation (4), Theorem 1) | `toRealState`, `driftVec`, `IsSmoothTestFun`, `fderiv_eq_of_eq_on_toRealState`, `isSmoothTestFun_of_hasCompactSupport`, `burstyGenerator`, `burstyGenerator_apply`, `burstyGenerator_congr_ext`, `tendsto_semigroupOp_quot_iff_koopman`, `pdmpSemigroup_domain_eq_koopmanSemigroup_domain`, `pdmpSemigroup_generator_eq_koopman_add`, `pdmpSemigroup_generator_eq`, `pdmpSemigroup_eq_of_generator_eq`, `toggleSwitch_generator_witness` |
| [Formalization Notes](#formalization-notes) | Section 5 (`article.tex`, lines 274 & 309) | Minor index typos in trajectory and Markov transition formulas with committed Lean counterexamples |

## Formalization Notes

### 1. Post-Jump State Index in the Continuous-Time Trajectory Formula

* **Source location**: `article.tex`, Section 5 (line 274), `arXiv:2507.01922v3`.
* **Statement in source**: For every $t \ge 0$ and $t \in [T_k, T_{k+1})$, line 274 writes
  $$(Y(t), Z(t)) = \varphi(Y_{k-1}, Z_{k-1}, t - T_k).$$
* **Note**: Earlier in the same paragraph (lines 263–272, and in Figure 3), the post-jump state at time $T_k$ is denoted $(Y_k, Z_k)$ (with $(Y_0, Z_0) = (y, z)$ at $T_0 = 0$), obtained by flowing from $(Y_{k-1}, Z_{k-1})$ over $U_k = T_k - T_{k-1}$ and adding the jump $S_k$. Writing $(Y_{k-1}, Z_{k-1})$ at line 274 omits the jump at $T_k$ (and leaves the $k = 0$ case referencing an undefined index $-1$).
* **Formalized statement**: For every $k \in \mathbb{N}$ and $t \in [T_k, T_{k+1})$,
  $$(Y(t), Z(t)) = \varphi(Y_k, Z_k, t - T_k),$$
  which is formalized in `Papers.arxiv_2507_01922.BurstyGeneNetwork.pdmpState` (`Papers/arxiv_2507_01922/Simulation.lean`) and used throughout `ae_simulateAlgo1_eq_pdmpState`, `integral_pdmpState_eq_semigroupOp`, and Theorem 1 (`pdmpSemigroup_generator_eq`).
* **Committed Lean counterexample**: `Papers.arxiv_2507_01922.erratum_postJump_index_counterexample` (`Papers/arxiv_2507_01922/WaitingTime.lean`), proved under standard Lean axioms. On the two-gene toggle-switch parameter set (`d0 = 0.7`, `d1 = 0.14`, `s1 = 1`, `b = 0.1`, `k0 = 0.07`, `k1 = 1.4`, `rateBound = 2.8`) starting from $(Y_0, Z_0) = (0, 0)$ at $t = 1$ with explicit trajectory $\omega$ satisfying $N(1)(\omega) = 1$ ($T_1(\omega) \le 1 < T_2(\omega)$) and a positive burst at $T_1(\omega)$, the line 274 expression $\varphi(Y_0, Z_0, 1 - T_1)$ stays at $(0, 0)$ whereas $\varphi(Y_1, Z_1, 1 - T_1) = \mathrm{pdmpState}(x_0, 1, \omega)$ has strictly positive mRNA coordinate $10 e^{-0.7(1 - T_1)} > 0$.

### 2. Inter-Arrival Time Index in the Multi-Step Markov Chain Transition Identity

* **Source location**: `article.tex`, Section 5 (line 309), `arXiv:2507.01922v3`.
* **Statement in source**: For every $k \ge 1$, lines 308–309 write
  $$\mathbb{E}_{y,z}[f(Y_k, Z_k)] = \mathbb{E}_{y,z}[P f(Y_{k-1}, Z_{k-1})] = \mathbb{E}_{y,z}[K_{U_{k-1}} J f(Y_{k-1}, Z_{k-1})].$$
* **Note**: For $k \ge 2$, the inter-arrival time $U_{k-1}$ was already used to construct $(Y_{k-1}, Z_{k-1})$ and is therefore not independent of $(Y_{k-1}, Z_{k-1})$. The transition from $(Y_{k-1}, Z_{k-1})$ to $(Y_k, Z_k)$ uses the fresh, independent inter-arrival time $U_k \sim \mathcal{E}(\lambda)$.
* **Formalized statement**: For every $k \ge 1$ (written in 0-based Lean indexing as $k + 1$),
  $$\mathbb{E}_{y,z}[f(Y_k, Z_k)] = \mathbb{E}_{y,z}[P f(Y_{k-1}, Z_{k-1})] = \mathbb{E}_{y,z}[K_{U_k} J f(Y_{k-1}, Z_{k-1})],$$
  formalized in `Papers.arxiv_2507_01922.BurstyGeneNetwork.integral_chainState_succ` and `integral_chainState_eq_pow_transitionOp` (`Papers/arxiv_2507_01922/WaitingTime.lean`).
* **Committed Lean counterexample**: `Papers.arxiv_2507_01922.erratum_interArrival_index_counterexample` (`Papers/arxiv_2507_01922/WaitingTime.lean`), proved under standard Lean axioms. For a one-gene network ($d_0 = 1$, $d_1 = 2$, $s_1 = 0$, $b = 1$, $k_{\mathrm{on}} = 0$, $\lambda = 1$) starting from $x_0 = (1, 0)$ and the compactly supported observable $f(y, z) = \max(1 - y, 0)\max(1 - z, 0) \in C_0(\mathbb{R}_+ \times \mathbb{R}_+, \mathbb{R})$, at $k = 2$ (1-based; reusing `interArrival 0` on `chainState x₀ 1`) we have $\mathbb{E}_{x_0}[K_{U_1} J f(Y_1, Z_1)] = \frac{2}{3} \neq \frac{3}{4} = \mathbb{E}_{x_0}[P f(Y_1, Z_1)]$.

## Source & Attribution

* **Title**: *Efficient stochastic simulation of gene regulatory networks using hybrid models of transcriptional bursting*
* **Authors / Creators**: Mathilde Gaillard, Ulysse Herbach
* **Copyright**: Copyright © 2025 Mathilde Gaillard, Ulysse Herbach (retained under the Creative Commons Attribution 4.0 International license)
* **Source Identifiers & Links**: [https://arxiv.org/abs/2507.01922](https://arxiv.org/abs/2507.01922) (`arXiv:2507.01922v3`), DOI: [https://doi.org/10.1007/978-3-032-01436-8_7](https://doi.org/10.1007/978-3-032-01436-8_7)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: This work is provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modification / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2507_01922.lean` and `Papers/arxiv_2507_01922/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, simulation algorithm, theorems, and proofs into Lean 4.
* **Non-Endorsement Notice**: Neither the original authors nor any affiliated institutions or publishers endorse this formalization or any modifications made herein.
