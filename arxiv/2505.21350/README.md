# Formalization of *Optimal Structure of Signal Networks for Efficient Information Aggregation* (`arXiv:2505.21350`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bernd Heidergott, Frank den Hollander, Ines Lindner, and Azadeh Parvaneh, *"Optimal Structure of Signal Networks for Efficient Information Aggregation"* (`arXiv:2505.21350`, 2025).

## Formalization Notes

All references below are to the compiled LaTeX source `Signal_network.tex` (`arXiv:2505.21350`).

### 1. Missing $k > 1$ Guard in the $j = 0$ Absorbed Key-Nodes ODE (Section 3.2, Theorem `th:tauk`, Eq. `ODEs`)

- **Source location**: `Signal_network.tex`, lines 535–564 (`\label{th:tauk}`, `\eqref{ODEs}`).
- **Note**: Theorem `th:tauk` is stated for all $k \ge 1$ and lists the first differential equation of `\eqref{ODEs}` without a $k > 1$ side condition (whereas the third equation explicitly carries the condition $k > 1$):
  $$\frac{\mathrm{d}}{\mathrm{d}t}\,p_0(t) = p_1(t)\mu(\hat{a}(t)) - p_0(t)k\lambda(\hat{a}(t)), \qquad \frac{\mathrm{d}}{\mathrm{d}t}\,p_k(t) = p_{k-1}(t)\lambda(\hat{a}(t)),$$
  together with $p_0(0) = 1$, $p_1(0) = 0$, and $p_0(t) + p_1(t) = 1$. When $k = 1$, the state $S_1$ is absorbing ($q_{1,0}(t) = 0$), so the exact equation is $\frac{\mathrm{d}}{\mathrm{d}t} p_0(t) = -p_0(t)\lambda(\hat{a}(t))$. Adding the two unguarded equations at $k = 1$ gives $\frac{\mathrm{d}}{\mathrm{d}t}(p_0(t) + p_1(t)) = p_1(t)\mu(\hat{a}(t))$, which forces $p_1(t) \equiv 0$ whenever $\mu(\hat{a}(t)) > 0$ and contradicts $p_1'(0) = \lambda(0) > 0$.
- **Lean counterexample & amended theorem**:
  - General disproof: `Papers.arxiv_2505_21350.not_sum_eq_one_of_unguarded_k_eq_one_ode` (`Papers/arxiv_2505_21350/KeyNodesLyapunov.lean`).
  - Concrete specialization to $(\lambda, \mu) = (0.45, 0.65)$: `Papers.arxiv_2505_21350.not_sum_eq_one_of_unguarded_k_eq_one_ode_const` (`Papers/arxiv_2505_21350/RateFamilies.lean`).
  - Repaired $j = 0$ equation valid for all $k \ge 1$: `Papers.arxiv_2505_21350.hasDerivWithinAt_keyNodesAbsorbedProb_zero` (`Papers/arxiv_2505_21350/AbsorbedKeyNodesODE.lean`).

### 2. $k = 1$ Expected Hitting Times and $k_c(0.4)$ in Tables 1 and 2 (Section 4.1–4.2, Tables `tab:merged` and `tab:etauk`)

- **Source location**: `Signal_network.tex`, lines 701–740 and lines 757–771.
- **Note**: Integrating the unguarded $k = 1$ equation from `\eqref{ODEs}` yields $p_1^{\mathrm{unguarded}}(t) = \hat{a}(t)$ instead of the absorbed survival law $1 - p_1(t) = \exp(-\int_0^t \lambda(\hat{a}(s))\,\mathrm{d}s)$, producing the underestimated $k = 1$ values `1.37, 0.79, 0.62, 0.78, 0.72` in Table 1 and `86.94` in Table 2:
  1. For constant rates $\lambda(a) = 0.45$ and $\mu(a) = 0.65$ (Table 1, column 1), the exact absorbed $k = 1$ expectation is $\mathbb{E}[\tau_1] = \int_0^\infty \mathrm{e}^{-0.45 t}\,\mathrm{d}t = \frac{20}{9} \approx 2.222$ (versus `1.37`), while $\mathbb{E}[\tau_2] = \frac{400}{81} \approx 4.938$ matches `4.94` and $\hat{\tau}^{0.4} = \frac{\log 45}{1.1} \approx 3.461$ matches `3.46`. Comparing distances to $\hat{\tau}^{0.4}$,
     $$\left|\frac{\log 45}{1.1} - \frac{20}{9}\right| \approx 1.238 < \left|\frac{\log 45}{1.1} - \frac{400}{81}\right| \approx 1.478,$$
     so the exact optimal key-node count under constant rates $(0.45, 0.65)$ at $\gamma = 0.4$ is $k_c(0.4) = 1$ rather than the boldfaced value $2$.
  2. For constant-exponential rates $\lambda(a) = 1$ and $\mu(a) = \mathrm{e}^a$ (Table 1, column 3), at $k = 1$ the absorbed chain leaves state $0$ at constant rate $1$, so $\mathbb{E}[\tau_1] = \int_0^\infty \mathrm{e}^{-t}\,\mathrm{d}t = 1$ (versus `0.62`).
- **Lean proofs & repaired evaluations**:
  - General $k = 1$ survival integral: `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_one` (`Papers/arxiv_2505_21350/TableVerification.lean`).
  - Exact `(0.45, 0.65)` values (`20/9` for $k = 1$, `400/81` for $k = 2$, and $\log 45 / (11/10)$ for $\hat{\tau}^{0.4}$): `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_const_one`, `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_const_two`, and `Papers.arxiv_2505_21350.meanFieldTriggerTime_const_two_fifths` (`Papers/arxiv_2505_21350/RateFamilies.lean`).
  - Exact optimal count $k_c(0.4) = 1$ for `(0.45, 0.65)`: `Papers.arxiv_2505_21350.optimalKeyNodes_const_two_fifths_eq_one` (`Papers/arxiv_2505_21350/TableVerification.lean`).
  - Exact $k = 1$ expectation `1` for `(1, e^a)`: `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_constExp_one` (`Papers/arxiv_2505_21350/TableVerification.lean`).

## Source & Attribution

- **Title**: *Optimal Structure of Signal Networks for Efficient Information Aggregation*
- **Author(s)**: Bernd Heidergott, Frank den Hollander, Ines Lindner, Azadeh Parvaneh
- **Copyright**: Copyright © 2025 Bernd Heidergott, Frank den Hollander, Ines Lindner, Azadeh Parvaneh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21350 (`arXiv:2505.21350v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2505_21350` are proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized in full generality**:
  - Exogenous activation profiles, holding durations, and Gompertz exponential hazard rates (Sections 1.1 and 1.3).
  - The $2^n \times 2^n$ continuous-time Markov generator on finite simple graphs, local active-neighbor fractions, Kolmogorov drift identities, network and key-node trigger hitting times $\tau^\gamma$ and $\tau_k$, critical and optimal key-node counts $k_c^-(\gamma), k_c^+(\gamma), k_c(\gamma)$ with closest-expectation optimality, and conditional hazard-rate limits (Section 2.1, Remark 2.1).
  - Mean-field product generators and exact Kemeny–Snell strong lumpability onto the $(k + 1)$-state birth-death generator along the active key-node count (Sections 2.2–2.3).
  - The autonomous mean-field activation fraction ODE, existence/uniqueness on $[0, 1]$, and deterministic trigger time $\hat{\tau}^\gamma$ with attainment and finite reachability (Section 3.1).
  - The absorbed $(k + 1)$-state key-nodes coupled ODE system (with the $k = 1$ boundary equation repaired; see `## Formalization Notes`), uniqueness on $[0, T]$, superharmonic Lyapunov exponential decay of survival probabilities, integrability $\int_0^\infty (1 - p_k(t))\,\mathrm{d}t < \infty$, and asymptotic absorption $p_k(t) \to 1$ (Section 3.2).
  - Canonical Poisson-uniformized jump-chain realization of the time-inhomogeneous key-node process, proving $\mathbb{E}[\tau_k] = \int_0^\infty (1 - p_k(t))\,\mathrm{d}t < \infty$, the pre-trigger conditional state probability formula, and the activation hazard rate $m_k(t) = \lambda(\hat{a}(t))\,p_{k-1}(t)/(1 - p_k(t))$ (Sections 3.2–3.3).
  - Analytical properties (Lipschitz regularity, monotonicity, positivity, dominance) for all six rate-function pairs in Section 4, exact closed-form integrals for constant rates `(0.45, 0.65)` and $k = 1$ constant-exponential rates `(1, exp(a))`, and discrete verification of the optimal key-node selections across Tables 1–3.
- **Scope note on Section 4**: For the non-constant rate pairs in Section 4 where the source paper integrates coupled nonlinear ODEs numerically in R, this formalization proves the analytical regularity/dominance properties, the general $k = 1$ survival integral formula, and exact closed-form values where elementary primitives exist rather than floating-point ODE quadrature.

## Module Structure

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Sec 1.1, 1.3, 2.1 | `Papers/arxiv_2505_21350/NetworkModel.lean` | Exogenous activation, Gompertz law, graph configurations, $2^n$-state generator, Kolmogorov drift |
| Sec 2.1–2.3 | `Papers/arxiv_2505_21350/TriggerAndLumping.lean` | Hitting times $\tau^\gamma, \tau_k$, $k_c(\gamma)$ optimality, hazard limit, Kemeny–Snell strong lumpability |
| Sec 3.1 | `Papers/arxiv_2505_21350/MeanFieldActivation.lean` | Autonomous activation fraction ODE $\hat{a}(t)$ and deterministic trigger time $\hat{\tau}^\gamma$ |
| Sec 3.2 (ODEs) | `Papers/arxiv_2505_21350/AbsorbedKeyNodesODE.lean` | Absorbed $(k+1)$-state ODE system (repaired at $k = 1$) and uniqueness |
| Sec 3.2 (Decay) | `Papers/arxiv_2505_21350/KeyNodesLyapunov.lean` | Superharmonic Lyapunov exponential survival decay, integrability, and $k = 1$ counterexample |
| Sec 3.2–3.3 | `Papers/arxiv_2505_21350/StochasticKeyNodes.lean` | Jump-chain realization, $\mathbb{E}[\tau_k] = \int_0^\infty (1 - p_k(t))\,\mathrm{d}t$, pre-trigger law, $m_k(t)$ |
| Sec 4.1–4.2 | `Papers/arxiv_2505_21350/RateFamilies.lean` | Six rate pairs, analytical properties, and closed-form `(0.45, 0.65)` evaluations |
| Sec 3.2, 4.1–4.2 | `Papers/arxiv_2505_21350/TableVerification.lean` | General $k = 1$ integral, `(1, e^a)` evaluation, $k_c(0.4)$ analysis, table checks, star-graph witness |
| Umbrella | `Papers/arxiv_2505_21350.lean` | Re-exports all modules above |
