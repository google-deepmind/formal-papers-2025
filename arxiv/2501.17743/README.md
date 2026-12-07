# A Note on the Cucker-Smale Model with Time Delay and Communication Failures

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* **Author**: Elisa Continelli
* **Title**: *A note on the Cucker-Smale model with time delay and communication failures*
* **Source**: `arXiv:2501.17743v2` (published in *Bollettino dell'Unione Matematica Italiana*, DOI: `10.1007/s40574-025-00495-2`)
* **Umbrella module**: `Papers.arxiv_2501_17743` (`Papers/arxiv_2501_17743.lean`)

## Scope and Foundational Summary

All definitions, lemmas, propositions, remarks, and theorems in Sections 2, 3, and 4 of `arXiv:2501.17743v2` are formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or conditional open-conjecture hypotheses.

* **State space and trajectories**: Agent positions and velocities $x_i, v_i : \mathbb{R} \to \mathbb{R}^d$ for $i \in \{1, \dots, N\}$ ($N \ge 2$) are modeled on `EuclideanSpace ℝ (Fin d)`. Because the intermittent communication weight $\alpha : [0, +\infty) \to [0, 1]$ is only Lebesgue-measurable (`AEStronglyMeasurable α (volume.restrict (Ici 0))`), solutions to both the pointwise-delayed system (`Papers.arxiv_2501_17743.IsPointwiseDelaySol`) and the distributed-delayed system (`Papers.arxiv_2501_17743.IsDistributedDelaySol`) are formulated as Carathéodory trajectories (locally absolutely continuous on $[0, +\infty)$, matching continuous initial histories on $[-\bar\tau, 0]$, satisfying $\dot{x}_i(t) = v_i(t)$ everywhere on $(0, +\infty)$ and the velocity alignment equation almost everywhere on $(0, +\infty)$), with proved equivalences (`Papers.arxiv_2501_17743.isPointwiseDelaySol_iff_integral`, `Papers.arxiv_2501_17743.isDistributedDelaySol_iff_integral`) to the corresponding integral equations.
* **Uniformity in the number of agents $N$**: Both single-trajectory flocking theorems (`Papers.arxiv_2501_17743.exists_posDiam_le_and_velDiam_exp_decay_pointwise`, `Papers.arxiv_2501_17743.exists_posDiam_le_and_velDiam_exp_decay_distributed`) and uniform-in-$N$ formulations (`Papers.arxiv_2501_17743.exists_uniform_posDiam_le_and_velDiam_exp_decay_pointwise`, `Papers.arxiv_2501_17743.exists_uniform_posDiam_le_and_velDiam_exp_decay_distributed`) are proved, establishing that the position-diameter bound $d^*$ (or $\rho^*$) and exponential decay rate $\mu$ (or $\nu$) depend only on $(\psi, \bar\tau, T, \tilde{\alpha})$ and initial-history bounds — never on the agent count $N \ge 2$ or ambient dimension $d$. Unnormalized Persistence Excitation corollaries (`Papers.arxiv_2501_17743.isAsymptoticFlocking_pointwise_of_integral_ge`, `Papers.arxiv_2501_17743.isAsymptoticFlocking_distributed_of_integral_ge`) also eliminate the WLOG normalization $T \ge \bar\tau$.
* **Global Carathéodory existence and concrete planar witnesses**: Supplementing the paper's citation to functional differential equation existence theory (Section 2), `Existence.lean` proves global Carathéodory existence via the method of steps (`Papers.arxiv_2501_17743.exists_isPointwiseDelaySol`, `Papers.arxiv_2501_17743.exists_isDistributedDelaySol`) whenever the delay has a positive lower bound $\tau_0 > 0$ and $\psi$ is globally Lipschitz, and `Witnesses.lean` constructs concrete non-collinear $N = 3, d = 2$ trajectories with periodic full-interval communication blackouts ($\alpha = 0$ on $[2k, 2k+1)$), time-varying delays, and a non-monotone decaying influence function $\psi(r) = (2 + \sin r) / \sqrt{1 + r^2}$ (`Papers.arxiv_2501_17743.exists_nontrivial_pointwise_flocking_witness`, `Papers.arxiv_2501_17743.exists_nontrivial_distributed_flocking_witness`).
* **Source discrepancies**: Equation (2.1) prints delayed position differences in place of velocity differences in the acceleration equation, and Section 3 contains two minor typographical slips in intermediate proof displays (Equations (3.28) and (3.34)). All three are documented with compiling positive-delay counterexamples in `ErrataCounterexample.lean`; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source location (`arXiv:2501.17743v2`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2.1)–(2.6), Def. 2.1, Rem. 2.2) | `Papers/arxiv_2501_17743/Basic.lean` | `posDiam`, `velDiam`, `IsAsymptoticFlocking`, `influenceSup`, `runningMin`, `tendsto_integral_runningMin_atTop_iff_of_antitone`, `IsPersistentlyExcited`, `exists_isPersistentlyExcited_of_pos`, `pointwiseCommRate`, `IsPointwiseDelaySol`, `isPointwiseDelaySol_iff_integral` |
| Section 2, Theorem 2.1 (Eqs. (2.8)–(2.9)) | `Papers/arxiv_2501_17743/PointwiseDelay.lean` | `exists_posDiam_le_and_velDiam_exp_decay_pointwise`, `exists_uniform_posDiam_le_and_velDiam_exp_decay_pointwise`, `isAsymptoticFlocking_pointwise`, `isAsymptoticFlocking_pointwise_of_integral_ge` |
| Section 3.1 (Lemma 3.1, Def. 3.1, Lemma 3.2, Rem. 3.3, Lemmas 3.4–3.6) | `Papers/arxiv_2501_17743/Basic.lean`, `FlockingEngine.lean`, `PointwiseDelay.lean` | `genVelDiam`, `initVelSup`, `initPosOsc`, `inner_vel_mem_Icc_pointwise`, `norm_vel_sub_le_genVelDiam_pointwise`, `velDiam_le_genVelDiam_pointwise`, `genVelDiam_succ_le_pointwise`, `norm_vel_le_initVelSup_pointwise`, `inner_vel_sub_le_exp_pointwise`, `genVelDiam_succ_le_velDiam_add_pointwise`, `norm_pos_sub_delayed_le_pointwise` |
| Section 3.2 (Def. 3.2, Rem. 3.7, Prop. 3.8, Lyapunov proof of Thm. 2.1) | `Papers/arxiv_2501_17743/Basic.lean`, `FlockingEngine.lean`, `PointwiseDelay.lean` | `commLowerBound`, `stepContractionStar`, `stepContraction`, `div_mul_commLowerBound_le_pointwiseCommRate`, `velDiam_mul_le_pointwise`, `genVelDiam_succ_le_one_sub_mul_pointwise`, `lyapunovEnergy`, `lyapunovFunctional`, `lyapunovFunctional_le_two_mul`, `exists_uniform_flocking_of_stepContraction` |
| Section 4 (Eqs. (4.39)–(4.43), Lemma 4.1, Def. 4.1, Lemma 4.2, Rem. 4.3, Lemmas 4.4–4.6, Def. 4.2, Rem. 4.7, Prop. 4.8, Thm. 4.9) | `Papers/arxiv_2501_17743/Basic.lean`, `DistributedDelay.lean` | `distCommRate`, `distDelayNorm`, `IsDistributedDelaySol`, `isDistributedDelaySol_iff_integral`, `inner_vel_mem_Icc_distributed`, `norm_vel_sub_le_genVelDiam_distributed`, `norm_vel_le_initVelSup_distributed`, `inner_vel_sub_le_exp_distributed`, `genVelDiam_succ_le_velDiam_add_distributed`, `norm_pos_sub_delayed_le_distributed`, `div_mul_commLowerBound_le_distCommRate`, `velDiam_mul_le_distributed`, `genVelDiam_succ_le_one_sub_mul_distributed`, `exists_posDiam_le_and_velDiam_exp_decay_distributed`, `exists_uniform_posDiam_le_and_velDiam_exp_decay_distributed`, `isAsymptoticFlocking_distributed`, `isAsymptoticFlocking_distributed_of_integral_ge` |
| Section 2 (Eq. (2.1)) & Section 3 (Eqs. (3.28), (3.34)) discrepancies | `Papers/arxiv_2501_17743/ErrataCounterexample.lean` | `IsLiteralPosCoupledSol`, `exists_pos_delay_literalPosCoupledSol_not_flocking`, `exists_zero_vel_init_literalPosCoupledSol_violating_bounds`, `exists_pos_delay_pointwiseSol_violating_printed_secondestimate`, `exists_pos_delay_pointwiseSol_violating_unscaled_lim2` |
| Section 2 global Carathéodory existence | `Papers/arxiv_2501_17743/Existence.lean` | `exists_isPointwiseDelaySol`, `exists_isDistributedDelaySol` |
| Intended-domain planar blackout witnesses ($N = 3, d = 2$) | `Papers/arxiv_2501_17743/Witnesses.lean` | `witnessInfluence`, `witnessBlackoutWeight`, `witnessInitPos`, `witnessInitVel`, `exists_nontrivial_pointwise_flocking_witness`, `exists_nontrivial_distributed_flocking_witness` |

## Formalization Notes

**Paper**: Elisa Continelli, *"A note on the Cucker-Smale model with time delay and communication failures"*, `arXiv:2501.17743v2` (DOI: `10.1007/s40574-025-00495-2`).

The notes below record three typographical discrepancies in `arXiv:2501.17743v2` where a printed equation or intermediate proof display does not hold literally under the paper's standing assumptions, together with the corresponding Lean counterexamples in `Papers/arxiv_2501_17743/ErrataCounterexample.lean` and the amended formulations proved in `Papers/arxiv_2501_17743/PointwiseDelay.lean` and `Papers/arxiv_2501_17743/FlockingEngine.lean`. (Note that the source LaTeX defines equation numbers as `section.equation` without resetting the equation counter at each section, so Section 3 equations are numbered `(3.10)`–`(3.38)` and Section 4 equations are numbered `(4.39)`–`(4.67)`.)

---

### 1. Position Differences Printed in Place of Velocity Differences in Equation (2.1)

* **Source location**: `arXiv:2501.17743v2`, Section 2, Equation (2.1), referenced in Definition 2.1, Theorem 2.1, and Section 3.1.
* **Description**: Equation (2.1) writes the second-order Cucker-Smale acceleration equation as
  $$\frac{d}{dt} v_i(t) = \sum_{j : j \neq i} \alpha(t) b_{ij}(t) \bigl(x_j(t - \tau(t)) - x_i(t)\bigr),$$
  with delayed position differences $x_j(t - \tau(t)) - x_i(t)$ rather than velocity differences $v_j(t - \tau(t)) - v_i(t)$. Throughout Section 3 — in particular in the proof of Proposition 3.8, as well as in the distributed-delay system Equation (4.39) in Section 4 — the derivative of $v_i(t)$ is evaluated using velocity differences $v_j(t - \tau(t)) - v_i(t)$. When position differences are used literally, the system becomes a conservative or oscillatory position-coupled system rather than a dissipative velocity-alignment model, so velocity invariance, window-diameter contraction, and asymptotic flocking do not hold.
* **Lean counterexamples** (`Papers/arxiv_2501_17743/ErrataCounterexample.lean`):
  * `Papers.arxiv_2501_17743.exists_pos_delay_literalPosCoupledSol_not_flocking`: constructs a smooth two-agent one-dimensional antiphase harmonic trajectory $x_0(t) = (\cos t) e_0$, $x_1(t) = (-\cos t) e_0$, $v_0(t) = (-\sin t) e_0$, $v_1(t) = (\sin t) e_0$ solving `Papers.arxiv_2501_17743.IsLiteralPosCoupledSol` with strictly positive constant delay $\tau(t) = 2\pi = \bar\tau > 0$, constant influence $\psi \equiv 1/2$, and constant weight $\alpha \equiv 1$ ($T = \tilde{\alpha} = 2\pi$), satisfying every standing and local assumption of Section 2 and Theorem 2.1 while maintaining $D_n = 2$ and $d_V(\pi/2 + 2\pi k) = 2$ for all $n, k \in \mathbb{N}$ (counterexample to Proposition 3.8, Equation (2.9) in Theorem 2.1, and Definition 2.1).
  * `Papers.arxiv_2501_17743.exists_zero_vel_init_literalPosCoupledSol_violating_bounds`: constructs a two-agent one-dimensional solution to `Papers.arxiv_2501_17743.IsLiteralPosCoupledSol` with stationary initial history on $[-1, 0]$ ($C_0^V = D_0 = 0$) and $\tau \equiv 0 \in [0, 1]$ that accelerates to $\|v_1(\pi/2)\| = 1$ and $d_V(\pi/2) = 2$, giving a counterexample to Lemmas 3.1, 3.2, and 3.4 as well as Proposition 3.8 and Theorem 2.1.
* **Formalized statement**: `Papers.arxiv_2501_17743.IsPointwiseDelaySol` (`Papers/arxiv_2501_17743/Basic.lean`) models the velocity-alignment Cucker-Smale equation $\frac{d}{dt} v_i(t) = \sum_{j \neq i} \alpha(t) b_{ij}(t) (v_j(t - \tau(t)) - v_i(t))$, for which Lemmas 3.1–3.6, Proposition 3.8, and Theorem 2.1 are proved in `Papers/arxiv_2501_17743/PointwiseDelay.lean`.

---

### 2. Sign Typo in Exponent of Intermediate Display (3.28)

* **Source location**: `arXiv:2501.17743v2`, Section 3.2, proof of Proposition 3.8, Equation (3.28).
* **Description**: Passing from the preceding unnumbered display,
  $$d_V(n T) \le \left(1 - e^{-K T} \phi(n T) \int_{n T - T}^{n T} \alpha(s)\,ds\right) D_{n-1},$$
  via the Persistence Excitation lower bound $\int_{n T - T}^{n T} \alpha(s)\,ds \ge \tilde{\alpha}$ to Equation (3.28), the minus sign in the exponent $-K T$ is omitted, printing $d_V(n T) \le (1 - e^{K T} \phi(n T) \tilde{\alpha}) D_{n-1}$. Both the definition of $C_n^*$ and the statement of Proposition 3.8 (Equation (3.24)) use the intended factor $e^{-K T} \phi(n T) \tilde{\alpha}$ (compare also Equation (4.65) in the distributed-delay proof). Because $e^{K T} \phi(n T) \tilde{\alpha}$ can exceed $1$, the printed right-hand side in Equation (3.28) can become strictly negative when $D_{n-1} > 0$.
* **Lean counterexample** (`Papers/arxiv_2501_17743/ErrataCounterexample.lean`):
  * `Papers.arxiv_2501_17743.exists_pos_delay_pointwiseSol_violating_printed_secondestimate`: constructs an exact smooth solution $x_0(t) = (-e^{-t}) e_0$, $x_1(t) = e^{-t} e_0$, $v_0(t) = e^{-t} e_0$, $v_1(t) = (-e^{-t}) e_0$ to `Papers.arxiv_2501_17743.IsPointwiseDelaySol` with strictly positive constant delay $\tau(t) = 1 = \bar\tau > 0$, $\psi \equiv (1 + e)^{-1}$, and $\alpha \equiv 1$ ($T = \tilde{\alpha} = 2(1 + e) \ge \bar\tau$), satisfying all hypotheses of Theorem 2.1 and entering Case II (Equation (3.27)) at $n = 2$, for which the intended $-K T$ inequality holds while the printed $+K T$ inequality in Equation (3.28) fails.
* **Formalized statement**: `Papers.arxiv_2501_17743.velDiam_mul_le_pointwise` and `Papers.arxiv_2501_17743.genVelDiam_succ_le_one_sub_mul_pointwise` (`Papers/arxiv_2501_17743/PointwiseDelay.lean`) retain the factor $e^{-K T}$ in `Papers.arxiv_2501_17743.stepContractionStar` and `Papers.arxiv_2501_17743.stepContraction`.

---

### 3. Omitted $e^{-K T}$ Prefactor When Copying the Integral Term of $\mathcal{W}(t)$ in Equation (3.34)

* **Source location**: `arXiv:2501.17743v2`, Section 3.2, proof of Theorem 2.1, Equation (3.34) (and the immediately preceding unnumbered displays in the same proof).
* **Description**: In the definition of the Lyapunov functional $\mathcal{W}(t)$, the prefactor $\frac{e^{-K T}}{3}$ multiplies the integral term (matching the derivative computation immediately below it, where $\frac{1}{3} e^{-K T}$ cancels $-T D_{3n} \tilde{C}_{3n+2}$). When the integral term is copied in the monotonicity chain and Equation (3.34), the factor $e^{-K T}$ is omitted, writing $\frac{1}{3} \int_0^{\dots} \le \mathcal{W}(2 T)$ instead of $\frac{e^{-K T}}{3} \int_0^{\dots} \le \mathcal{W}(2 T)$. Since $e^{-K T} < 1$, the unscaled inequality fails on stationary separated configurations where $\mathcal{E}(2 T) = 0$ and the integral is strictly positive, whereas retaining $\frac{e^{-K T}}{3}$ yields the exact bound needed to deduce Equation (3.35).
* **Lean counterexample** (`Papers/arxiv_2501_17743/ErrataCounterexample.lean`):
  * `Papers.arxiv_2501_17743.exists_pos_delay_pointwiseSol_violating_unscaled_lim2`: exhibits a two-agent one-dimensional stationary separated solution $x_0(t) = 0$, $x_1(t) = e_0$, $v_0(t) = v_1(t) = 0$ to `Papers.arxiv_2501_17743.IsPointwiseDelaySol` with strictly positive constant delay $\tau(t) = 1 = \bar\tau > 0$, $\psi \equiv 1$, and $\alpha \equiv 1$ ($T = \tilde{\alpha} = 1$), satisfying all hypotheses of Theorem 2.1, for which the $\frac{e^{-K T}}{3}$-weighted bounds hold while both unscaled $\frac{1}{3}$ displays (the finite-$t$ bound and Equation (3.34)) are false.
* **Formalized statement**: `Papers.arxiv_2501_17743.lyapunovFunctional` (`Papers/arxiv_2501_17743/Basic.lean`), `Papers.arxiv_2501_17743.lyapunovFunctional_le_two_mul`, and `Papers.arxiv_2501_17743.exists_uniform_flocking_of_stepContraction` (`Papers/arxiv_2501_17743/FlockingEngine.lean`) retain the prefactor $\frac{e^{-K T}}{3}$ throughout.

## Source & Attribution

- **Title**: *A note on the Cucker-Smale model with time delay and communication failures*
- **Author(s)**: Elisa Continelli
- **Copyright**: Copyright © 2025 Elisa Continelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17743 (`arXiv:2501.17743v2`); DOI: https://doi.org/10.1007/s40574-025-00495-2 (*Bollettino dell'Unione Matematica Italiana*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
