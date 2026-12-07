# Game-theoretic Regulated Decentralized Coordination for Airspace Sector Overload Mitigation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the game-theoretic model, self-prioritizing cooperation threshold,
potential-game and finite-termination analysis, and decentralized overload mitigation algorithm
from `arXiv:2511.13770v3`. All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of:

- Jaehan Im, Daniel Delahaye, David Fridovich-Keil, and Ufuk Topcu,
  *Game-theoretic Regulated Decentralized Coordination for Airspace Sector Overload Mitigation*,
  `arXiv:2511.13770v3` (2026), `main.tex` and `appendix.tex`.

---

### 1. Non-integer-multiple dwell durations in Theorem 1

- **Source location**: Theorem 1 (Equations (11) and (12), `main.tex`) and Proof of Theorem 1 (`Appendix A`, `appendix.tex`).
- **Statement in source**: Defining $W_i := \sum_{f \in \mathcal{F}_i} \sum_{j \in \mathcal{S}_f \setminus \{i\}} (q_{fj}(0) - e_{fj}(0))$, Theorem 1 states that if $\kappa < \Delta\tau / \max_{i \in \mathbf{M}} W_i$, then no agent adopts an action that increases its own cumulative overload. In Appendix A (`appendix.tex`), the proof bounds the aggregate overload reduction across other sectors by $\Delta L_{-i} \ge -W_i$, arguing that moving a flight spending duration $q_{fj}(0) - e_{fj}(0)$ in sector $j \ne i$ can reduce cumulative overload by at most that continuous dwell duration.
- **Note**: In the discrete-time occupancy model (`main.tex`), a flight $f$ contributes $1$ unit of occupancy to sector $j$ at every discrete time bin $\tau \in \mathcal{T}$ satisfying $\tau \in [e_{fj}(x_f), q_{fj}(x_f))$, contributing $\Delta\tau$ to cumulative overload whenever $\ell_j^\tau(\mathbf{x}) > 0$. When $q_{fj}(0) - e_{fj}(0)$ is not an integer multiple of $\Delta\tau$, a half-open interval of length $d > 0$ can contain $\lceil d / \Delta\tau \rceil$ time bins spaced by $\Delta\tau$, contributing $\lceil d / \Delta\tau \rceil \Delta\tau > d$ to cumulative overload. Consequently, $\Delta L_{-i}$ can be strictly smaller than $-W_i$, and the bound $\kappa < \Delta\tau / \max_{i \in \mathbf{M}} W_i$ is insufficient without a grid-alignment hypothesis.
- **Counterexample (`Papers/arxiv_2511_13770/SelfPrioritization.lean`)**:
  - `Papers.arxiv_2511_13770.AirspaceOverloadModel.selfPrioCounterexampleModel`: a two-sector, three-flight, five-bin instance ($\mathbf{M} = \{0, 1\}$, $\mathcal{T} = \{0, 1, 2, 3, 4\}$, $\Delta\tau = 1$, $D_0 = D_1 = 1$, $\mathcal{A} = \{0, 2\}$) in which flight $0$ (owned by agent $0$) traverses sector $0$ on $[0, 1)$ and sector $1$ on $[1, 2.01)$ (`selfPrioCounterexample_disjoint_intervals`), flight $1$ (owned by agent $1$) traverses sector $1$ on $[1, 3)$, and flight $2$ (owned by agent $1$) traverses sector $0$ on $[2, 3)$. Here $W_0 = 1.01$ and $W_1 = 1$, so $\kappa = 4/5 < 1 / 1.01 = \Delta\tau / \max_i W_i$.
  - `Papers.arxiv_2511_13770.AirspaceOverloadModel.selfPrioCounterexample_feasible_deviation` and `Papers.arxiv_2511_13770.AirspaceOverloadModel.selfPrioCounterexample_not_isSelfPrioritizing`: from the feasible profile $\mathbf{x}_0 = (0, 0, 0) \in \mathcal{A}^3$, shifting flight $0$ to $a = 2 \in \mathcal{A}_0$ is feasible, reduces $J_0$ from $8/5$ to $1$, and increases $L_0$ from $0$ to $1$.
- **Repairs formalized (`Papers/arxiv_2511_13770/SelfPrioritization.lean`)**:
  1. **Unconditional bin-ceiling repair** (`isSelfPrioritizing_of_lt_binLength_div_max_ceiling`): replacing $W_i$ by the bin-ceiling dwell time $W_i^{\mathrm{bin}} := \sum_{f \in \mathcal{F}_i} \sum_{j \ne i} \lceil (q_{fj}(0) - e_{fj}(0)) / \Delta\tau \rceil \Delta\tau$ yields $\Delta L_{-i} \ge -W_i^{\mathrm{bin}}$ (`otherOverload_sub_ge_neg_binCeilingDwellTime`) and self-prioritization for all $0 \le \kappa < \Delta\tau / \max_{i \in \mathbf{M}} W_i^{\mathrm{bin}}$ with arbitrary real entry/exit times and actions.
  2. **Exact original bound under integer-multiple dwell durations** (`isSelfPrioritizing_of_lt_binLength_div_max`): assuming every cross-sector dwell duration $q_{fj}(0) - e_{fj}(0)$ ($j \ne \mathrm{owner}(f)$) is a natural-number multiple of $\Delta\tau$, $W_i^{\mathrm{bin}} = W_i$ and the original bound $0 \le \kappa < \Delta\tau / \max_{i \in \mathbf{M}} W_i$ holds.

---

### 2. Omitted cost-improvement antecedent in Definition 3 display equation (`main.tex`)

- **Source location**: Definition 3 (`Self-prioritizing cooperative behavior`, Equation (10), `main.tex`).
- **Statement in source**: The prose states that agent $i$ exhibits self-prioritizing cooperative behavior *"if it adopts a cooperative action only when that action does not increase its own overload"*, and Appendix A (`appendix.tex`) verifies that any deviation with $\Delta L_i > 0$ satisfies $J_i(\mathbf{x}'_i) - J_i(\mathbf{x}) > 0$ (*"Such a deviation cannot be cost-improving and therefore will not be adopted"*). However, the accompanying display equation (Equation (10)) writes
  $$L_i(\mathbf{x}'_i(a)) \le L_i(\mathbf{x}), \quad \mathbf{x} \in \mathcal{A}^n,\, \forall a \in \mathcal{A}_i,$$
  omitting the antecedent $J_i(\mathbf{x}'_i(a)) \le J_i(\mathbf{x})$.
- **Discrepancy & formalization**: Without the cost-improvement antecedent $J_i(\mathbf{x}'_i(a)) \le J_i(\mathbf{x})$, the display inequality quantifies over arbitrary feasible actions $a \in \mathcal{A}_i$—including actions that increase agent $i$'s own overload and are rejected by agent $i$'s cost minimization (as refuted in the fifth conjunct of `selfPrioCounterexample_not_isSelfPrioritizing`). The formalization defines `AirspaceOverloadModel.IsSelfPrioritizing` with the intended antecedent $J_i(\mathbf{x}'_i(a)) \le J_i(\mathbf{x}) \implies L_i(\mathbf{x}'_i(a)) \le L_i(\mathbf{x})$, matching the prose of Definition 3 and the proof in Appendix A.

---

### 3. Explicit discrete-bin regularity fields, strict cost-improvement steps, and totalization guards

- **Source location**: Section 3 (`main.tex:73-112`), Definition 1 (`main.tex:151-166`), Theorem 1 (`main.tex:207-220`), Appendix A (`appendix.tex:190,197`), and Algorithm 1 (`main.tex:392`).
- **Regularity & step conditions formalized**:
  1. `AirspaceOverloadModel` (`Papers/arxiv_2511_13770/Model.lean:87-113`) makes explicit the standing discrete-bin and action-set regularity assumptions implicit in Section 3 (`main.tex:73-112`): positive bin length $\Delta\tau > 0$ (`binLength_pos`), inter-bin separation $|\tau_1 - \tau_2| \ge \Delta\tau$ for distinct bins $\tau_1 \ne \tau_2$ (`binSpacing`, used in Theorem 1 to bound the number of occupied bins in any real dwell interval), ordered nominal entry/exit times $e_{fi}(0) \le q_{fi}(0)$ (`entryTime_le_exitTime`, with equality on non-traversed sectors), and nonemptiness of the discrete action set $\mathcal{A}$ (`actionSet_nonempty`).
  2. `RestrictedBestResponseStep` and `BestResponseStep` (`Papers/arxiv_2511_13770/Convergence.lean:226-265`) require strict cost improvement $J_i(\mathbf{x}') < J_i(\mathbf{x})$ alongside best-response optimality, matching the accepted-update condition stated in Appendix A (`appendix.tex:190,197`) and Algorithm 1 (`main.tex:392`) rather than the unguarded inclusion $x_i^{(t+1)} \in \mathrm{BR}_i(\mathbf{x}^{(t)})$ in Definition 1, Equation (7) (`main.tex:163-165`), under which stationary repetitions would preclude finite-step termination.
  3. The division-form Theorem 1 statements (`isSelfPrioritizing_of_lt_binLength_div_max_ceiling` and `isSelfPrioritizing_of_lt_binLength_div_max` in `Papers/arxiv_2511_13770/SelfPrioritization.lean:486-521`) include explicit $0 \le \kappa$ (the standing cooperativeness assumption from `main.tex:190`) and positive-denominator guards ($0 < \max_i W_i^{\mathrm{bin}}$ / $0 < \max_i W_i$) for real division, while the division-free formulations `isSelfPrioritizing_of_mul_lt_binLength_ceiling` and `isSelfPrioritizing_of_mul_lt_binLength_of_dwell_nat_mul` cover the zero-dwell case without positive-denominator hypotheses.

## Source & Attribution

- **Title**: *Game-theoretic Regulated Decentralized Coordination for Airspace Sector Overload Mitigation*
- **Author(s)**: Jaehan Im, Daniel Delahaye, David Fridovich-Keil, Ufuk Topcu
- **Copyright**: Copyright © 2026 Jaehan Im, Daniel Delahaye, David Fridovich-Keil, Ufuk Topcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13770 (`arXiv:2511.13770v3`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, lemmas, theorems, proofs, and algorithmic specifications
in Sections 3–5 and Appendix A of `arXiv:2511.13770v3`, together with formal counterexamples and
repairs for two discrepancies in Section 4.1 documented in
`## Formalization Notes` (Section 6 and Appendices B–C report empirical
evaluations on confidential European/BREST FIR flight traffic data and are outside the theoretical
theorem scope):

- **`Papers.arxiv_2511_13770.Model`** (`Papers/arxiv_2511_13770/Model.lean`):
  Discrete-time airspace overload system (`AirspaceOverloadModel`), per-agent departure-delay
  profiles (`AgentAction`, `agentProfileEquiv`), unilateral updates (`unilateralUpdate`),
  sector-time occupancy $C_{ji}^\tau(\mathbf{x})$, instantaneous overload $\ell_i^\tau(\mathbf{x})$,
  cumulative overload $L_i(\mathbf{x})$ (Eq. (3)), feasibility condition
  $\sum_{i \in \mathbf{M}} L_i(\mathbf{x}^\star) = 0$ (Eq. (4)), invariance of $C_{jk}^\tau$ for
  $j \ne i$ under unilateral updates (Eq. (5)), cooperativeness-weighted cost function
  $J_i(\mathbf{x})$ (Eq. (9)), and equivalence with `GameTheory.IsBestResponseOn` and
  `GameTheory.IsNashEquilibriumOn` (Definition 1).
- **`Papers.arxiv_2511_13770.SelfPrioritization`** (`Papers/arxiv_2511_13770/SelfPrioritization.lean`):
  Self-prioritizing cooperative behavior (`IsSelfPrioritizing`, Definition 3), external dwell time
  $W_i$ (Eq. (11)), granularity step lower bound $\Delta L_i \ge \Delta\tau$, unconditional
  bin-ceiling dwell bound $\Delta L_{-i} \ge -W_i^{\mathrm{bin}}$ and amended Theorem 1
  (`isSelfPrioritizing_of_lt_binLength_div_max_ceiling`), exact original bound
  $0 \le \kappa < \Delta\tau / \max_{i \in \mathbf{M}} W_i$ under integer-multiple dwell durations
  (`isSelfPrioritizing_of_lt_binLength_div_max`), and a concrete two-sector counterexample
  (`selfPrioCounterexampleModel`, `selfPrioCounterexample_not_isSelfPrioritizing`) refuting
  the unaligned Theorem 1 bound and unguarded Definition 3 display inequality.
- **`Papers.arxiv_2511_13770.Potential`** (`Papers/arxiv_2511_13770/Potential.lean`):
  Overloaded sector-time set $\mathcal{O}(\mathbf{x})$ (Eq. (13)), potential function
  $\Phi(\mathbf{x})$ (Eq. (14)), exact potential property whenever $\mathcal{O}(\mathbf{x}'_i) =
  \mathcal{O}(\mathbf{x})$ (Theorem 2, `agentCost_sub_eq_potentialFn_sub_of_overloadedPairs_eq`),
  unconditional exact potential game at $\kappa = 1$ (Lemma 1,
  `isExactPotential_agentUtility_one`), newly overloaded sector-time set
  $\mathcal{O}_f(\mathbf{x}, \mathbf{x}'_i)$ (Eq. (15)), no-new-overload restriction
  (`IsNoNewOverload`, Definition 4), and strict subset decrease
  $\mathcal{O}(\mathbf{x}'_i) \subsetneq \mathcal{O}(\mathbf{x})$ whenever $\mathcal{O}$ changes
  (Lemma 2, `overloadedPairs_ssubset_of_isNoNewOverload_of_ne`).
- **`Papers.arxiv_2511_13770.Convergence`** (`Papers/arxiv_2511_13770/Convergence.lean`):
  Admissible best responses (`IsAdmissibleBestResponse`), admissible pure Nash equilibria
  (`IsAdmissibleNashEquilibrium`), quantitative finite-step bound
  $k < (|\mathbf{M}|\,|\mathcal{T}| + 1)\,|\mathcal{A}|^{|\mathcal{F}|}$ and finite-time
  termination under the no-new-overload restriction (Theorem 3,
  `restrictedBestResponsePath_length_lt` and `exists_restrictedBestResponsePath_to_equilibrium`),
  unified convergence of best-response dynamics for $\kappa = 1$ and $0 \le \kappa < 1$
  (Theorem 4, `convergence_brd`), global optimality of overload-free solutions at $\kappa = 1$
  (Theorem 5, `isFeasible_isMinOn_potentialFn_one`), and a concrete two-sector witness
  (`twoSectorWitnessModel`).
- **`Papers.arxiv_2511_13770.Algorithm`** (`Papers/arxiv_2511_13770/Algorithm.lean`):
  Local admissible best-response optimization problem (`chooseAdmissibleBestResponse`, Eq. (17)),
  sequential round-robin decentralized overload mitigation mechanism (`domAgentStep`, `domSweep`,
  `runDOM`, Algorithm 1), finite-round termination and equilibrium/feasibility soundness
  (`runDOM_sound_and_terminates`), and execution witness (`twoSectorWitness_runDOM_sound`).

## Building

```bash
lake build
```
