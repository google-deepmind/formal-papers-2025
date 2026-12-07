# Discrete Lyapunov Functional for Cyclic DDEs with Time-Variable or State-Dependent Delay

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Discrete Lyapunov functional for cyclic systems of differential equations with time-variable or state-dependent delay*
- **Author(s)**: István Balázs, Ábel Garab
- **Copyright**: Copyright © 2025 István Balázs, Ábel Garab (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03648 (`arXiv:2502.03648v1`); DOI: https://doi.org/10.1016/j.jde.2025.113768; Journal of Differential Equations 452(2026), 113768
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This folder contains a complete Lean 4 formalization of István Balázs and Ábel Garab's paper on the integer-valued discrete Lyapunov functional $V(x_t, -\tau(t))$ for unidirectional cyclic systems of delay differential equations with time-variable or state-dependent delay:
$$\dot{x}^i(t) = f^i(t, x^i(t), x^{i+1}(t)) \quad (0 \le i < N), \qquad \dot{x}^N(t) = f^N(t, x^N(t), x^0(\eta(t))).$$

All definitions, lemmas, propositions, theorems, remarks, and applications in Sections 1–4 of the compiled LaTeX source (`Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms. Section 5 (*Concluding remarks*) contains informal discussion of possible future generalizations and open directions with no theorem claims.

Two minor repairable discrepancies in the compiled source are documented in [Formalization Notes](#formalization-notes), each with an explicit standard-Lean-axioms counterexample and a sharp repair used to prove all downstream results.

## Module Structure

All declarations live strictly in `namespace Papers.arxiv_2502_03648` and are re-exported by `Papers/arxiv_2502_03648.lean`.

| Module | Contents |
| --- | --- |
| `Defs.lean` | Compact domain $\mathbb{K} = [-r, 0] \cup \{1, \dots, N\}$, phase space $\mathcal{C}_{\mathbb{K}} = C(\mathbb{K}, \mathbb{R})$, $\mathcal{C}_{\mathbb{K}}^1$, $\mathcal{C}_{\mathbb{K}, L_0}$, solution segments $x_t$, `CyclicDDE` and hypotheses `(H_1)`–`(H_5)`, $\mathrm{sc}$, $V^\pm$, and regularity sets $\mathcal{R}_a$. |
| `SignChanges.lean` | Properties of $\mathrm{sc}$ and $V^\pm$, cut additivity (Remark 3.1), and lower semi-continuity of $V$ (Lemma 2.1(i)). |
| `RegularityFiniteness.lean` | Finiteness of zeros and $V$ on $\mathcal{R}_a$, shift lemmas, and counterexample `counterexample_unadjusted_SZero_N_zero` for the $N = 0, \delta = -1$ $\mathcal{S}^0$ sign factor. |
| `RegularityNeighbourhood.lean` | Uniform $\varepsilon$-neighbourhood separation and derivative/value lower bounds around simple zeros in $\mathcal{R}_a$. |
| `RegularityContinuityHelpers.lean` | Monotonicity and local sign-change upper-bound lemmas on $\varepsilon$-neighbourhoods of simple zeros. |
| `RegularityContinuity.lean` | Continuity and finiteness of $V(\cdot, \cdot)$ on $\mathcal{R}_a$ in the $\mathcal{C}_{\mathbb{K}}^1$ topology (Lemma 2.1(ii)). |
| `LinearReduction.lean` | Exponential rescaling to the nonautonomous linear cyclic system (Lemma 2.2(i)–(v)) and local node sign persistence (Remark 3.2). |
| `LinearDynamicsHelpers.lean` | Local sign propagation, greedy discrete alternating sequences, and continuity of the segment map. |
| `ZeroInvariance.lean` | Forward and backward zero invariance on active delay domains $\mathbb{K}_{-\tau(t)}$ and full segments $\mathcal{C}_{\mathbb{K}}$ (sharp Lemma 2.2(iii)). |
| `LocalSignPreservationHelpers.lean` | Splitting inequalities and strict alternating sequences with greedy discrete suffix. |
| `LocalSignPreservation.lean` | Local right-hand sign-change preservation on truncated domains. |
| `Monotonicity.lean` | Nonincreasing property of $t \mapsto V(x_t, -\tau(t))$ along solutions (Theorem 3.3). |
| `DroppingHelpers.lean` | Backward-integration sign-change creation lemmas across interior triplets and boundary flips. |
| `DroppingCases.lean` | Case 1, Case 2, and Case 3 auxiliary lemmas for strict dropping. |
| `Dropping.lean` | Strict drop $V(x_{\eta^2(t)}, -\tau(\eta^2(t))) > V(x_t, -\tau(t))$ at double zeros for all $N \ge 0$ (Theorem 3.4). |
| `Regularization.lean` | Regularization $x_t \in \mathcal{R}_{-\tau(t)}$ when $V$ is constant across $\eta^3(t)$ to $t$ (Theorem 3.5) and eventual regularization. |
| `ErrataCounterexamples.lean` | Explicit counterexamples for the finite-interval history gap ($t - r \notin I$) in Lemma 2.2(iii), Theorem 3.4, and Theorem 3.5. |
| `InfiniteOscillation.lean` | Infinite oscillation points (Definition 3.6), Lemma 3.7, and Remark 3.8 (autonomous `(H_1)` + `(H_2)` $\implies$ `(H_4)`). |
| `Finiteness.lean` | Finiteness of $V$ along backwards-bounded entire solutions via Gronwall's inequality (Theorem 3.9) and on pullback and global attractors using canonical `PaperLib` attractor carriers (Theorem 3.10). |
| `ThresholdDelay.lean` | State-dependent cyclic DDE framework and threshold-type delay verification of `(H_3)` and `(H_5)` (Section 4.1). |
| `ImplicitDelay.lean` | Implicit two-value delay well-posedness and Lipschitz continuity (Proposition 4.1), strict monotonicity of $\eta$ (Proposition 4.2), and finiteness of $V$ for autonomous $R$ (Proposition 4.3). |

## Formalization Map

All Lean identifiers below are in `namespace Papers.arxiv_2502_03648`.

| Paper Result | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Phase space $\mathbb{K}, \mathcal{C}_{\mathbb{K}}, \mathcal{C}_{\mathbb{K}}^1, x_t$ | Sec. 2.1, L181–209 | `KSet`, `PhaseSpace`, `IsC1Segment`, `c1Norm`, `segment`, `IsSolOn`, `IsEntireSol` (`Defs.lean`) |
| $\mathrm{sc}, V^\pm, V, \mathcal{R}_a$ | Sec. 2.2, L211–252 | `signChanges`, `vPlus`, `vMinus`, `lyapunovV`, `lyapunovVAt`, `RegularSet` (`Defs.lean`) |
| Lemma 2.1(i) (`le:V-cont`) | Sec. 2.2, L256–259 | `lyapunovVAt_le_liminf` (`SignChanges.lean`) |
| Lemma 2.1(ii) (`le:V-cont`) | Sec. 2.2, L260–262 | `tendsto_lyapunovVAt_of_mem_regularSet` (`RegularityContinuity.lean`), `lyapunovVAt_lt_top_of_mem_regularSet` (`RegularityFiniteness.lean`) |
| Lemma 2.2(i)–(v) (`th:x_t`) | Sec. 2.3, L356–364 | `linearReduction_isSolOn`, `linearReduction_segment_eq_factor_mul`, `linearReduction_zero_invariant`, `linearReduction_signChanges_and_lyapunovV_eq`, `linearReduction_mem_regularSet` (`LinearReduction.lean`), `zero_invariant_trunc_of_isSolOn`, `zero_invariant_segment_of_hist` (`ZeroInvariance.lean`) |
| Remark 3.1 (`re:cut`) | Sec. 3.1, L399–401 | `signChanges_eq_add_of_ne_zero` (`SignChanges.lean`) |
| Remark 3.2 (`re:theta`) | Sec. 3.1, L403–405 | `eventually_segment_mul_pos_of_ne_zero` (`LinearReduction.lean`) |
| Theorem 3.3 (`thm:V-decreasing`) | Sec. 3.1, L409–411 | `lyapunovVAt_antitone_along_sol` (`Monotonicity.lean`) |
| Theorem 3.4 (`thm:V-dropping`) | Sec. 3.1, L476–478 | `lyapunovVAt_strict_drop_of_double_zero`, `lyapunovVAt_strict_drop_of_double_zero_of_hist` (`Dropping.lean`) |
| Theorem 3.5 (`thm:solutions-regularize`) & eventual regularization | Sec. 3.1, L555–559 | `regularize_of_lyapunovVAt_eq_iter3`, `eventually_mem_regularSet_of_lyapunovVAt_lt_top` (`Regularization.lean`) |
| Definition 3.6 (IOP) | Sec. 3.2, L594–596 | `IsInfiniteOscillationPoint` (`InfiniteOscillation.lean`) |
| Lemma 3.7 (`le:iop`) | Sec. 3.2, L598–600 | `eq_zero_of_isInfiniteOscillationPoint`, `isInfiniteOscillationPoint_eta` (`InfiniteOscillation.lean`) |
| Remark 3.8 | Sec. 3.2, L616–618 | `isLinearlyBounded_of_autonomous` (`InfiniteOscillation.lean`) |
| Theorem 3.9 (`th:x_0`) | Sec. 3.2, L622–628 | `eq_zero_of_orbit_zeros`, `lyapunovVAt_lt_top_of_backwardsBounded` (`Finiteness.lean`) |
| Theorem 3.10 (`thm:V-is-finite-on-A`) | Sec. 3.2, L676–678 | `lyapunovVAt_lt_top_on_pullbackAttractor`, `lyapunovVAt_lt_top_on_compactPullbackAttractor`, `lyapunovVAt_lt_top_on_globalAttractor` (`Finiteness.lean`) |
| Threshold-type delay | Sec. 4.1, L698–723 | `thresholdDelay_spec`, `thresholdDelay_iterate_integral`, `thresholdDelay_iterate_strictMono_and_lip`, `thresholdDelay_isValidDelay_and_uniformLip` (`ThresholdDelay.lean`) |
| Proposition 4.1 (`prop:delay:twov:welldefined-lip`) | Sec. 4.2, L744–748 | `implicitDelay_wellDefined_and_lip` (`ImplicitDelay.lean`) |
| Proposition 4.2 (`prop:delay:twov:eta`) | Sec. 4.2, L791–794 | `implicitDelay_eta_strictMono`, `implicitDelay_isValidDelay` (`ImplicitDelay.lean`) |
| Proposition 4.3 (`th:x_0_r`) | Sec. 4.2, L815–821 | `implicitDelay_eq_zero_of_orbit_zeros`, `implicitDelay_lyapunovVAt_lt_top` (`ImplicitDelay.lean`) |
| Errata counterexamples | See [Formalization Notes](#formalization-notes) | `counterexample_unadjusted_SZero_N_zero` (`RegularityFiniteness.lean`), `counterexample_backward_zero_invariance_and_dropping_regularize`, `counterexample_regularize_nonC1_without_hist` (`ErrataCounterexamples.lean`) |

## Canonical Carriers

- Phase spaces use Mathlib's `ContinuousMap` (`C(KSet r N, ℝ)`), derivatives use `ContDiffOn ℝ 1` and `HasDerivWithinAt`, Banach fixed points use `ContractingWith`, and Theorem 3.10 uses the canonical attractor carriers `Dynamics.Semigroup.IsEvolutionProcess`, `IsProcessStrictlyInvariant`, `IsPastBoundedFamily`, `IsCompactPullbackAttractor` (`PaperLib.Dynamics.InfiniteDimensional.PullbackAttractor`) and `IsContinuousSemigroup`, `IsCompactGlobalAttractor` (`PaperLib.Dynamics.Semigroup.Defs`).

## Formalization Notes

Compiled source: `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`, István Balázs and Ábel Garab, *Discrete Lyapunov functional for cyclic systems of differential equations with time-variable or state-dependent delay*, Journal of Differential Equations 452 (2026), 113768).

The two items below are minor, repairable discrepancies in the compiled source text. For each item, we formalize a concrete counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp repaired statement, and prove all downstream results of the paper.

### 1. Missing Feedback Sign Factor $\delta$ in $\mathcal{S}^0$ when $N = 0$

- **Location**: Section 2.2, `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex:243` (`arXiv:2502.03648`).
- **Issue**: For $N = 0$, the text specifies defining $\mathcal{S}^0$ by replacing $\varphi(1)$ with $\varphi(a)$, giving
  $$\varphi(0) = 0 \implies \dot{\varphi}(0)\varphi(a) > 0,$$
  without the feedback sign factor $\delta \in \{1, -1\}$. When $N = 0$ and $\delta = -1$, the equation $\dot{x}^0(t) = f^0(t, x^0(t), x^0(\eta(t)))$ satisfies $\delta v f^0(t, 0, v) > 0$, so at a simple zero $x^0(t) = 0$ one has $\delta \dot{x}^0(t) x^0(\eta(t)) > 0$ (i.e., $\dot{\varphi}(0)\varphi(a) < 0$), not $\dot{\varphi}(0)\varphi(a) > 0$. Without the factor $\delta$, both Lemma 2.1(ii) and Theorem 3.5 fail for $N = 0$ and $\delta = -1$.
- **Verified counterexample**: `Papers.arxiv_2502_03648.counterexample_unadjusted_SZero_N_zero` (`RegularityFiniteness.lean`) constructs $\varphi(s) = s(s + \tfrac{1}{2})$ on $[-1, 0]$ with $r = 1$, $a = -1$, $N = 0$, $\delta = -1$. It satisfies $\varphi \in \mathcal{S}_{-1} \cap \mathcal{S}^*_{-1}$ and $\dot{\varphi}(0)\varphi(-1) = \tfrac{1}{4} > 0$, with $V^-(\varphi, -1) = 1$, while $\varphi_n(s) = s(s + \tfrac{1}{2}) + \tfrac{1}{16(n+2)}$ converges to $\varphi$ in $\mathcal{C}_{\mathbb{K}}^1$ with $V^-(\varphi_n, -1) = 3$ for every $n \in \mathbb{N}$.
- **Sharp repair**: Define $\mathcal{S}^0$ for $N = 0$ by $\varphi(0) = 0 \implies \delta \dot{\varphi}(0)\varphi(a) > 0$ (`SZero` in `Defs.lean`). With this factor, Lemma 2.1(ii) (`tendsto_lyapunovVAt_of_mem_regularSet`) and Theorem 3.5 (`regularize_of_lyapunovVAt_eq_iter3`) hold uniformly for all $N \ge 0$ and $\delta \in \{1, -1\}$.

### 2. Finite-Interval History Gap when $\tau(t) < r$ and $t - r \notin I$

- **Locations**:
  - Section 2.3, Lemma 2.2(iii) (, `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex:360`, `arXiv:2502.03648`);
  - Section 3.1, Theorem 3.4 (, `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex:476`, `arXiv:2502.03648`);
  - Section 3.1, Theorem 3.5 (, `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex:557`, `arXiv:2502.03648`).
- **Issue**: On an interval $I$ bounded below where $\tau(t) < r$ and $t - r \notin I$, the ODE on $I$ only evaluates $x^0$ at times $\eta(s) \ge \eta(\inf I) > \inf I - r$. Consequently:
  1. A solution $x$ on $I$ can vanish identically on $I$ (and on the active delay domain $\mathbb{K}_{-\tau(t)} = [-\tau(t), 0] \cup \{1, \dots, N\}$) while its full segment $x_t \in \mathcal{C}_{\mathbb{K}}$ is nonzero solely on the inactive history subinterval $[-r, -\tau(t))$. This violates literal backward zero invariance in Lemma 2.2(iii) ($x_{t_0} = 0$ while $x_t \ne 0$ for $t < t_0$), literal Theorem 3.4 ($x_t \ne 0$ with $x_t(i) = x_t(i+1) = 0$ yet $V(x_{\eta^2(t)}, -\tau(\eta^2(t))) = V(x_t, -\tau(t)) = 0$), and literal Theorem 3.5 ($x_t \ne 0$, $x_t \in \mathcal{C}_{\mathbb{K}}^1$, and $V$ constant from $\eta^3(t)$ to $t$, yet $x_t \notin \mathcal{R}_{-\tau(t)}$).
  2. When $3\tau < r$, the hypothesis $\eta^3(t) \in I$ does not imply $t - r \in I$, so a non-differentiable corner in the initial history on $[t - r, \inf I)$ persists in $x_t$, giving a strictly positive solution with $x_t \notin \mathcal{C}_{\mathbb{K}}^1$ and hence $x_t \notin \mathcal{R}_{-\tau(t)}$ (Theorem 3.5).
- **Verified counterexamples**:
  - `Papers.arxiv_2502_03648.counterexample_backward_zero_invariance_and_dropping_regularize` (`ErrataCounterexamples.lean`): $N = 0$, $\delta = 1$, $\eta(t) = t - 1$, $r = 10$, $I = [0, 10]$, $f^0(t, u, v) = v$, and $x^0(t) = \max(0, -1 - t)^2$. This $C^1$ solution satisfies `(H_1)`–`(H_3)`, has $x_{10} = 0$ and $x_0 \ne 0$, and at $t = 3$ satisfies $\eta^2(3) = 1 \in I$, $\eta^3(3) = 0 \in I$, $x_3 \ne 0$, $x_3 \in \mathcal{C}_{\mathbb{K}}^1$, $x^0(3) = x^1(3) = 0$, $V(x_3, -1) = V(x_1, -1) = V(x_0, -1) = 0$, and $x_3 \notin \mathcal{R}_{-1}$.
  - `Papers.arxiv_2502_03648.counterexample_regularize_nonC1_without_hist` (`ErrataCounterexamples.lean`): strictly positive solution on $I = [0, 3]$ with $N = 0$, $\delta = 1$, $\eta(t) = t - 1$, $r = 10$, $\eta^3(3) = 0 \in I$, $x_3 > 0$ on $\mathbb{K}$, $V(x_0, -1) = V(x_3, -1) = 0$, yet $x_3 \notin \mathcal{C}_{\mathbb{K}}^1$ and $x_3 \notin \mathcal{R}_{-1}$.
- **Sharp repairs**:
  - **Lemma 2.2(iii)**: Forward zero invariance holds unconditionally on full segments (`linearReduction_zero_invariant`). Two-sided zero invariance holds unconditionally on active domains $\mathbb{K}_{-\tau(t)}$ (`zero_invariant_trunc_of_isSolOn`) and on full segments $\mathcal{C}_{\mathbb{K}}$ whenever $t_0 \le t$ or $t - r \in I$ (`zero_invariant_segment_of_hist`).
  - **Theorem 3.4**: Holds unconditionally when $x_t$ does not vanish identically on the active domain $\mathbb{K}_{-\tau(t)}$ (`lyapunovVAt_strict_drop_of_double_zero`), and on full segments $x_t \ne 0 \in \mathcal{C}_{\mathbb{K}}$ whenever $t - r \in I$ (`lyapunovVAt_strict_drop_of_double_zero_of_hist`).
  - **Theorem 3.5**: Holds whenever $t - r \in I$ in addition to $t, \eta^3(t) \in I$ (`regularize_of_lyapunovVAt_eq_iter3`). This condition is automatic for all entire solutions ($I = \mathbb{R}$) and for all $t \ge t_0 + r$ on half-line solutions $I = [t_0, \infty)$ (`eventually_mem_regularSet_of_lyapunovVAt_lt_top`).
