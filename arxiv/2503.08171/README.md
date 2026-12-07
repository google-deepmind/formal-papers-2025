# Sisyphus Random Walks in the Presence of Moving Traps (`arXiv:2503.08171v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shahar Hod, *"Sisyphus random walks in the presence of moving traps"* (`arXiv:2503.08171v1`, *Annals of Physics* 434, 168613 (2021)).

All definitions, propositions, lemmas, and theorems in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

## Formalization Notes

The notes below record mathematical discrepancies and omitted regime hypotheses identified while formalizing Shahar Hod, *"Sisyphus random walks in the presence of moving traps"* (`arXiv:2503.08171v1`, *Annals of Physics* 434, 168613 (2021)). Each item is accompanied by a verified repair and a compiling counterexample in Lean 4 under standard Lean axioms.

---

### 1. Unit-Step Hypothesis for Pre-Crossing Normalization (Section 2, Eq. (5))

- **Source statement (`arXiv:2503.08171v1`, Section 2, Eq. (5))**: Under the Section 2 assumptions that $x_T(t) > 0$ is monotonically non-decreasing, the paper writes
  $$N_{\text{tot}}(t) = 1 \quad \text{for} \quad t < x_T(t).$$
- **Note**: Even for strictly positive, monotonically non-decreasing trap trajectories $x_T$, the point condition $t < x_T(t)$ at time $t$ alone does not rule out absorption at an earlier step $s < t$ where $x_T(s) \le s$, followed by a multi-unit upward jump of $x_T$ above $t$. For instance, with $x_T(0) = x_T(1) = 1$ and $x_T(2) = 3$, we have $x_T(s) > 0$ for all $s$, `Monotone xT`, and $2 < x_T(2) = 3$, yet walkers stepping right at $t = 1$ are absorbed at position $1 = x_T(1)$, leaving $N_{\text{tot}}(2) = 1 - q < 1$ for every $q \in (0, 1)$. The normalization $N_{\text{tot}}(t) = 1$ holds whenever $s < x_T(s)$ for all $s \le t$ (`survivalProb_eq_one_of_forall_lt`), which follows from $t < x_T(t)$ under unit-bounded upward trap steps $\forall s \ge 1, x_T(s) - x_T(s - 1) \le 1$ (`totalPop_eq_one_of_lt`, `survivalProb_eq_one_of_lt`).
- **Formalized repair & counterexample**:
  - `survivalProb_eq_one_of_forall_lt` and `survivalProb_eq_one_of_lt_initial` ([`Model.lean`](Papers/arxiv_2503_08171/Model.lean)): prove `survivalProb q xT t = 1` under `∀ s ≤ t, s < xT s` or `t < xT 0` with `Monotone xT`.
  - `totalPop_eq_one_of_lt` and `survivalProb_eq_one_of_lt` ([`Recurrence.lean`](Papers/arxiv_2503_08171/Recurrence.lean)): prove `totalPop q xT t = 1` and `survivalProb q xT t = 1` from `t < xT t` under unit-bounded upward trap steps `∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1`.
  - `totalPop_multiJump_lt_ne_one` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2503_08171/ErrataAndWitnesses.lean)): constructs the positive monotone multi-jump trap `xT s = if s ≤ 1 then 1 else 3` with `2 < xT 2` and proves `0 < totalPop q xT 2 ∧ totalPop q xT 2 ≠ 1` for every `0 < q < 1`.

---

### 2. Regime Hypotheses for the Moving-Trap Absorption Recurrence (Section 3, Eq. (12) and Footnote `Notealph`)

- **Source statement (`arXiv:2503.08171v1`, Section 3, Eq. (12) and Footnote `Notealph`)**: On the post-crossing domain $x_T(t) < t$ (with boundary hitting $t = x_T(t)$ handled separately in Footnote `Notealph` via $S[t = x_T(t)] = 1 - q^{x_T(t)}$, i.e., $d(t) = q^{x_T(t)}$), the paper states
  $$d(t) = q^{x_T(t)} (1 - q) S(t - x_T(t) - 1)$$
  as the general recurrence for the fraction of walkers absorbed at step $t$.
- **Note**: Even on the post-crossing domain $x_T(t) < t$ (or at the hitting boundary $t = x_T(t)$ in Footnote `Notealph`), Eq. (12) and Footnote `Notealph` require both stationarity of the trap at step $t$ (`x_T(t) = x_T(t - 1)`) and unit-bounded upward trap steps (`∀ s ≥ 1, x_T(s) - x_T(s - 1) ≤ 1`). Whenever either condition fails—or when Eq. (12) is applied at the hitting boundary $t = x_T(t)$—the formula does not match the Markov chain dynamics:
  1. **Trap-advance steps (`x_T(t - 1) < x_T(t)`)**: Any walker surviving at time $t - 1$ had $x(t - 1) < x_T(t - 1) \le x_T(t) - 1$, so $x(t) \le x(t - 1) + 1 < x_T(t)$ and $d(t) = 0$. This refutes both Eq. (12) on post-crossing jump steps (`x_T(t - 1) < x_T(t) < t`) and Footnote `Notealph` ($S[t = x_T(t)] = 1 - q^{x_T(t)}$, $d(t) = q^{x_T(t)}$) when the trap simultaneously jumps onto $t = x_T(t)$.
  2. **Multi-unit upward jumps (`x_T(s) - x_T(s - 1) > 1`)**: A jump of size $\ge 2$ leaves the sites between $x_T(s - 1)$ and $x_T(s)$ unoccupied at time $s$, so on the subsequent stationary step $s + 1$ no walker reaches $x_T(s + 1)$ and $d(s + 1) = 0$ even though $x_T(s + 1) = x_T(s) < s + 1$.
  3. **Boundary-hit incompatibility with Eq. (12) (`t = x_T(t) = x_T(t - 1)`)**: At $t = x_T(t) = 1$ for a static trap, $d(1) = q$, whereas $q^{x_T(1)}(1 - q) s = q(1 - q) s < q$ for every probability-bounded value $s \in [0, 1]$ and $q \in (0, 1)$, confirming the separation between Footnote `Notealph` and Eq. (12).
- **Formalized repair & counterexamples**:
  - `absorbedAt_eq_recurrence`, `survivalProb_recurrence`, and `absorbedAt_piecewise` ([`Recurrence.lean`](Papers/arxiv_2503_08171/Recurrence.lean)): establish the exact four-case piecewise law for all non-decreasing unit-step traps.
  - `absorbedAt_unitJump_ne_recurrence`, `absorbedAt_jumpAtHit_ne_pow`, `absorbedAt_multiJump_ne_recurrence`, and `absorbedAt_staticTrap_at_hit_ne_recurrence` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2503_08171/ErrataAndWitnesses.lean)): construct explicit truncation-free counterexamples for every `0 < q < 1`.

---

### 3. Subleading Logarithmic Correction in the Characteristic Equation (Section 4, Eq. (16))

- **Source statement (`arXiv:2503.08171v1`, Section 4, Eq. (16))**: Substituting $c = x_T(t) + 1$ into the fixed-$c$ asymptotic formula $(1 - c / t)^d = 1 - c d / t + O(t^{-2})$, the paper writes
  $$q^{x_T(t)} = \frac{\beta}{(1 - q) t} + O(t^{-2}).$$
- **Note**: For the critical logarithmic trap $x_T(t) = \frac{1}{\ln(1/q)} \ln t + b$, the quantity $c = x_T(t) + 1$ grows logarithmically with $t$, so the quadratic Taylor term $\binom{d}{2} (c / t)^2$ contributes a $\Theta(\ln t / t^2)$ correction rather than $O(t^{-2})$. Consequently, the exact root $x^*(t)$ (`exactCharEqTrap q β t`) of the characteristic equation (14) satisfies
  $$(1 - q) q^{x^*(t)} = \frac{\beta}{t} - \frac{\beta^2}{\ln(1/q)} \frac{\ln t}{t^2} + O(t^{-2}),$$
  so the $O(t^{-2})$ remainder claim fails for every $0 < q < 1$ and $\beta > 0$.
- **Formalized repair & counterexample**:
  - `charEq_asymp_of_isLittleO` and `exactCharEqTrap_asymp` ([`CharEq.lean`](Papers/arxiv_2503_08171/CharEq.lean)): prove the exact $\Theta(\ln t / t^2)$ expansion.
  - `exactCharEqTrap_sub_not_isBigO` ([`CharEq.lean`](Papers/arxiv_2503_08171/CharEq.lean)) and `witness_exactCharEqTrap_not_isBigO` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2503_08171/ErrataAndWitnesses.lean)): prove that $(1 - q) q^{x^*(t)} - \beta / t$ is not $O(t^{-2})$.

---

### 4. Non-Universality of Power-Law Decay Across Trap Amplitudes $a$ (Section 5, Eq. (20))

- **Source statement (`arXiv:2503.08171v1`, Section 5, Eq. (20))**: Setting $x_T(t) = a \ln t + b$, the paper states that at late times the survival probability decays algebraically as $S(t) \sim \alpha t^{-\beta}$ with $\beta = (1 - q) q^b$.
- **Note**: Because $q^{a \ln t + b} = q^b t^{-a \ln(1/q)}$, the $1 / t$ balance required for power-law decay holds **only** at the critical slope $a = a_c := 1 / \ln(1/q)$:
  - In the **supercritical** regime $a > a_c$, $\sum_t q^{x_T(t)} < \infty$ and $S(t) \to S_\infty > 0$, so $t^\beta S(t) \to \infty$ for every $\beta > 0$.
  - In the **subcritical** regime $0 < a < a_c$, $S(t) \le C \exp(-c t^{1 - a \ln(1/q)})$ ($c > 0$), so $t^\beta S(t) \to 0$ for every $\beta \in \mathbb{R}$.
- **Formalized repair & counterexamples**:
  - `tendsto_survivalProb_supercritical`, `not_tendsto_rpow_mul_survivalProb_supercritical`, and `exists_unflooredDelaySol_supercritical` ([`SupercriticalRegime.lean`](Papers/arxiv_2503_08171/SupercriticalRegime.lean)).
  - `survivalProb_le_exp_of_subcritical`, `tendsto_rpow_mul_survivalProb_subcritical`, and `tendsto_rpow_mul_unflooredDelaySol_subcritical` ([`SubcriticalRegime.lean`](Papers/arxiv_2503_08171/SubcriticalRegime.lean)).

---

### 5. Floor-Induced Exponent Shift and Log-Periodic Oscillations in the Discrete Walk (Section 5, Eq. (20) and Footnote `Noteflo`)

- **Source statement (`arXiv:2503.08171v1`, Section 5, Eq. (20) and Footnote `Noteflo`)**: Footnote `Noteflo` remarks that in discrete lattice simulations $x_T(t)$ is rounded to an integer via $x_T(t) = \lfloor a \ln t + b \rfloor$, stating that the fractional rounding error $O(1 / \ln t)$ becomes negligible at asymptotically late times compared to the unfloored power-law decay $S(t) \sim \alpha t^{-\beta}$ with $\beta = (1 - q) q^b$.
- **Note**: At the critical slope $a_c = 1 / \ln(1/q)$, although $\lfloor a_c \ln t + b \rfloor / (a_c \ln t + b) = 1 + O(1 / \ln t)$, the survival probability depends exponentially on $x_T(t)$ via $q^{x_T(t)}$. Flooring partitions time into exponentially growing intervals $[q^b q^{-k}, q^b q^{-(k+1)})$ on which $q^{x_T(t)} = q^k$ is constant. Averaging $(1 - q) q^k$ over each plateau multiplies the effective decay exponent by $(1 - q) / (q \ln(1/q)) > 1$, yielding
  $$\beta_{\mathrm{fl}} = \beta \cdot \frac{1 - q}{q \ln(1 / q)} > \beta.$$
  Consequently, for the discrete walk with $x_T(t) = \lfloor a_c \ln t + b \rfloor$:
  1. $S(t) = \Theta(t^{-\beta_{\mathrm{fl}}})$ and $-\ln S(t) / \ln t \to \beta_{\mathrm{fl}} > \beta$, so $t^\beta S(t) \to 0$.
  2. $t^{\beta_{\mathrm{fl}}} S(t)$ exhibits persistent log-periodic oscillations between plateaus and does not converge to any constant prefactor $\alpha \in \mathbb{R}$.
  (By contrast, for the unfloored continuous-delay recurrence in Footnote `Noteosc`, $S(t) = \alpha t^{-\beta} (1 + \frac{\beta^2}{\ln(1/q)} \frac{\ln t}{t} + O(t^{-1}))$ holds without oscillation.)
- **Formalized repair & counterexamples**:
  - `hodFlooredBeta`, `hodBeta_lt_hodFlooredBeta` ([`FlooredTrapBounds.lean`](Papers/arxiv_2503_08171/FlooredTrapBounds.lean)), `survivalProb_critLogTrap_bounds`, `tendsto_neg_log_survivalProb_div_log_critLogTrap`, `tendsto_rpow_hodBeta_mul_survivalProb_zero`, and `not_tendsto_rpow_hodFlooredBeta_mul_survivalProb` ([`FlooredTrapAsymptotics.lean`](Papers/arxiv_2503_08171/FlooredTrapAsymptotics.lean)).
  - `tendsto_unflooredDelaySol_noteosc` and `exists_unflooredDelaySol_noteosc` ([`AsymptoticAnsatz.lean`](Papers/arxiv_2503_08171/AsymptoticAnsatz.lean)): establish the unfloored Footnote `Noteosc` asymptotic expansion on its exact continuous-delay domain.

## Source & Attribution

- **Title**: *Sisyphus random walks in the presence of moving traps*
- **Author(s)**: Shahar Hod
- **Copyright**: Copyright © 2025 Shahar Hod (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08171 (`arXiv:2503.08171v1`); Annals of Physics 434, 168613 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2503_08171` and are re-exported by [`Papers/arxiv_2503_08171.lean`](Papers/arxiv_2503_08171/Umbrella.lean):

- [`Model.lean`](Papers/arxiv_2503_08171/Model.lean): Transition kernel `sisyphusKernel`, path law `sisyphusPathLaw` via `TauCeti.Probability.markovChainLaw`, absorbed Ionescu–Tulcea process `trappedSisyphusTrajLaw` on `Option ℕ`, surviving population mass `popAt`, and survival probability `survivalProb`.
- [`Recurrence.lean`](Papers/arxiv_2503_08171/Recurrence.lean): Pre-crossing unit-step survival normalization `totalPop_eq_one_of_lt` / `survivalProb_eq_one_of_lt`, exact moving-trap absorption recurrence `absorbedAt_piecewise` across all four regimes (`t < x_T(t)`, trap step `x_T(t - 1) < x_T(t)`, first stationary hitting `t = x_T(t)`, and stationary post-crossing `x_T(t) = x_T(t - 1) < t`), plus static-trap Perron–Frobenius exponential decay `survivalProb_staticTrap_bounds` and `tendsto_neg_log_survivalProb_staticTrap`.
- [`CharEq.lean`](Papers/arxiv_2503_08171/CharEq.lean): Power-law characteristic equation `charEq_of_powerLaw`, critical logarithmic trap trajectory `hodTrapProfile (hodCritCoeff q) b`, vanishing trap velocity `tendsto_hodTrapVelocity_zero`, and sharp characteristic-root expansion `exactCharEqTrap_asymp` (together with `exactCharEqTrap_sub_not_isBigO`).
- [`DelayRecurrence.lean`](Papers/arxiv_2503_08171/DelayRecurrence.lean): Piecewise-linear interpolation `linInterp`, unfloored continuous-delay survival recurrence `IsUnflooredDelaySol`, and existence of positive antitone solutions `exists_unflooredDelaySol`.
- [`AsymptoticAnsatz.lean`](Papers/arxiv_2503_08171/AsymptoticAnsatz.lean): Sharp power-law decay and subleading logarithmic expansion `tendsto_unflooredDelaySol_noteosc` and `exists_unflooredDelaySol_noteosc` for the unfloored continuous-delay recurrence.
- [`MovingTrapBounds.lean`](Papers/arxiv_2503_08171/MovingTrapBounds.lean): Path-restart survival lower bound `markov_restart_survival_lower_bound` and canonical unit-step integer floor trap `logFloorTrap`.
- [`SupercriticalRegime.lean`](Papers/arxiv_2503_08171/SupercriticalRegime.lean): Strictly positive limiting survival `tendsto_survivalProb_supercritical` and `exists_unflooredDelaySol_supercritical` for `a > 1 / ln(1 / q)`.
- [`SubcriticalRegime.lean`](Papers/arxiv_2503_08171/SubcriticalRegime.lean): Stretched-exponential upper bounds `survivalProb_le_exp_of_subcritical` and `unflooredDelaySol_le_exp_of_subcritical` for `0 < a < 1 / ln(1 / q)`.
- [`FlooredTrapBounds.lean`](Papers/arxiv_2503_08171/FlooredTrapBounds.lean) & [`FlooredTrapAsymptotics.lean`](Papers/arxiv_2503_08171/FlooredTrapAsymptotics.lean): Shifted discrete decay exponent `hodFlooredBeta q b = hodBeta q b * ((1 - q) / (q * ln(1 / q))) > hodBeta q b`, sharp two-sided bounds `survivalProb_critLogTrap_bounds`, exact log-asymptotic exponent `tendsto_neg_log_survivalProb_div_log_critLogTrap`, and persistent log-periodic oscillations `not_tendsto_rpow_hodFlooredBeta_mul_survivalProb`.
- [`ErrataAndWitnesses.lean`](Papers/arxiv_2503_08171/ErrataAndWitnesses.lean): Explicit counterexamples to unconditioned formulas in `arXiv:2503.08171v1` and concrete parameter instantiations at `q = 1 / 2`.

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2503.08171v1`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Eq. (3) (static-trap exponential decay) | `staticTrap`, `staticTrapPoly`, `staticTrapRoot`, `survivalProb_staticTrap_bounds`, `tendsto_neg_log_survivalProb_staticTrap`, `tendsto_staticTrapRate_div_hod` |
| Section 2, Eq. (4) (Sisyphus walk dynamics) | `sisyphusKernel`, `sisyphusPathLaw`, `popAt_succ_zero`, `popAt_succ_succ`, `survivalProb_succ_of_pos`, `trappedSisyphusStep`, `trappedSisyphusTrajLaw` |
| Section 2, Eq. (5) (pre-trap normalization, repaired) | `survivalProb_eq_one_of_forall_lt`, `survivalProb_eq_one_of_lt_initial`, `totalPop_eq_one_of_lt`, `survivalProb_eq_one_of_lt`, `survivalProb_above_trap_eq_one` |
| Section 2, Eq. (6) & Section 3, Eq. (7) (population sum & survival probability) | `totalPop`, `survivalProb`, `totalPop_eq_sum_popAt`, `survivalProb_eq_sum_popAt`, `antitone_survivalProb`, `survivalProb_pos` |
| Section 3, Eqs. (8)–(11) (absorbed mass & boundary flux) | `absorbedAt`, `survivalProb_sub_absorbedAt`, `absorbedAt_eq_mul_popAt_top`, `absorbedAt_eq_pow_mul_popAt_zero` |
| Section 3, Eq. (12) & Footnote `Notealph` (moving-trap recurrence) | `absorbedAt_eq_pow_at_trap`, `survivalProb_eq_one_sub_pow_at_trap`, `absorbedAt_eq_recurrence`, `survivalProb_recurrence`, `absorbedAt_piecewise` |
| Section 4, Eqs. (13)–(16) (characteristic equation & expansion) | `charEq_of_powerLaw`, `one_sub_div_rpow_isBigO`, `charEq_asymp_of_isLittleO`, `exactCharEqTrap`, `exactCharEqTrap_asymp`, `exactCharEqTrap_sub_not_isBigO` |
| Section 4, Eqs. (17)–(19) (critical logarithmic trap) | `hodBeta`, `hodCritCoeff`, `hodTrapProfile`, `hodTrapVelocity`, `hodTrapProfile_rpow_mul_one_sub`, `tendsto_hodTrapVelocity_zero`, `exactCharEqTrap_sub_profile_isBigO` |
| Section 5, Eq. (20) & Footnote `Noteosc` (unfloored continuous-delay asymptotics) | `linInterp`, `IsUnflooredDelaySol`, `tendsto_unflooredDelaySol_noteosc`, `exists_unflooredDelaySol_noteosc` |
| Section 5, Eq. (20) & Footnote `Noteflo` (discrete floored trap & `a`-regimes) | `logFloorTrap`, `hodFlooredBeta`, `hodBeta_lt_hodFlooredBeta`, `survivalProb_critLogTrap_bounds`, `tendsto_neg_log_survivalProb_div_log_critLogTrap`, `not_tendsto_rpow_hodFlooredBeta_mul_survivalProb`, `tendsto_survivalProb_supercritical`, `survivalProb_le_exp_of_subcritical` |

## Source Notes & Clarifications

See `## Formalization Notes` for a complete record of boundary conditions, remainder terms, and parameter regimes clarified during formalization.
