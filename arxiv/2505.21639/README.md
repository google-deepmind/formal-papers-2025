# Apprenticeship Learning with Prior Beliefs Using Inverse Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mauricio Junca and Esteban Leiva, *"Apprenticeship learning with prior beliefs using inverse optimization"* (`arXiv:2505.21639v2`, DOI: `10.1007/s10994-026-07019-9`, *Machine Learning* (2026) 115:43).

## Source & Attribution

- **Title**: *Apprenticeship learning with prior beliefs using inverse optimization*
- **Author(s)**: Mauricio Junca, Esteban Leiva
- **Copyright**: Copyright © 2026 Mauricio Junca, Esteban Leiva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21639 (`arXiv:2505.21639v2`); DOI: https://doi.org/10.1007/s10994-026-07019-9; Machine Learning (2026) 115:43
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and algorithm convergence analyses in Sections 2–4 and Appendices A–B of `arXiv:2505.21639v2` are formalized inside `namespace Papers.arxiv_2505_21639` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

- Four minor mathematical gaps in the compiled preprint (`cor:optimalExpert`, `prop:suboptimalexpert`, `lemma:cu_grad` / Theorem 2 $\alpha$-branch scaling, and `theorem:SMDconvergence` initialization assumptions) are documented in [Formalization Notes](#formalization-notes), each paired with a compiling counterexample on a concrete finite MDP or convex-concave game and a proved sharp characterization or repair.
- Empirical case studies and plots in Section 5 and Appendix C (single-product inventory control and Gridworld numerical experiments) are not mathematical theorems and are outside the formalization scope.

## Module Structure

- [`Papers/arxiv-2505.21639.lean`](Papers/arxiv_2505_21639/): umbrella module re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2505_21639/Defs.lean): normalized discounted MDP value functions, occupancy measures, primal/dual MDP LPs (`eq:MDP-P`, `eq:MDP-D`), apprenticeship learning (`eq:lfd`), inverse optimization (`eq:FOP`, `eq:INVOPT`, `eq:IO-IRL`, `eq:dualAL`, `eq:IRL-IOproj`, `eq:IO-AL`), regularized min-max Lagrangian (`eq:newproblem`), bounded gradient estimators (`def:bounded_estimator`), $\ell_\infty$-$\ell_1$ convex-concave problems (`eq:convconc`), and **Lemma 3** (`lemma:boundValueFunction`: `abs_normValueFun_le_norm`, `normValueFun_le_one`).
- [`OccupancyAndDuality.lean`](Papers/arxiv_2505_21639/OccupancyAndDuality.lean): **Proposition 1** (`prop:puterman`: `occupancyPolyhedron_eq_image_occupancyMeasure`), **Proposition 2** (`prop:complementaryslackness`: `isMdpPrimalOptimal_iff_exists_dual_compSlack`, `isMdpPrimalOptimal_occupancyMeasure_iff`), dual uniqueness under $\nu_0 > 0$, policy-evaluation Bellman slack orthogonality (`dotProduct_slack_normValueFun_inducedPolicy_eq_zero`), and a concrete 2-state, 2-action witness.
- [`InverseOptAndAL.lean`](Papers/arxiv_2505_21639/InverseOptAndAL.lean): apprenticeship learning suboptimality guarantee (`IsApprenticePolicy.expectedDiscountedCost_le_add_lfdBetaStar`, `exists_isApprenticePolicy`), strong duality (`lfdBetaStar_eq_sSup_dualALObj`), general IO-to-MDP reductions, **Theorem 1** (`theorem:IO-IRL`: `mdpInvFeasibleSet_eq_fst_image_dualALArgmax`), **Corollary 1** (`cor:optimalExpert`: `isIRLIOFeasible_occupancyMeasure_iff`, counterexample `exists_optimal_for_cA_not_isIRLIOProjOptimal`, repaired `isIRLIOProjOptimal_occupancyMeasure_iff`, `existsUnique_isIRLIOProjOptimal`), **Proposition 3** (`prop:suboptimalexpert`: `IsIOALOptimal.exists_isOptimalPolicy_and_value`, counterexample `exists_optimalPolicy_optValue_not_isIOALOptimal`, sharp KKT characterization `isIOALOptimal_occupancyMeasure_iff`), and Section 3.4 conic and box-simplex saddle-point existence (`exists_isRLfDOptimalSolution`).
- [`LagrangianGradients.lean`](Papers/arxiv_2505_21639/LagrangianGradients.lean): Euclidean Lagrangian wrapper `rlfdEuclidObj`, convexity-concavity (`isLinfL1ConvexConcaveProblem_rlfdEuclidObj`), exact Fréchet gradients (`hasGradientAt_rlfdEuclidObj_left`, `hasGradientAt_rlfdEuclidObj_right`), and duality-gap bridge (`minmaxGap_rlfdEuclidObj_eq_rlfdGap`).
- [`GradientEstimators.lean`](Papers/arxiv_2505_21639/GradientEstimators.lean): primal $(c, u)$ and dual $\mu$ stochastic gradient estimators, **repaired Lemma 1** (`lemma:cu_grad`: `isBoundedEstimator_cuGradEst`) with counterexample to the paper's missing $|S||A|$ square (`not_isBoundedEstimator_cuGradEst_paperBound`), **Lemma 2** (`lemma:mu_grad`: `isSimplexBoundedEstimator_muGradEst`, `isSimplexBoundedEstimator_muGradEst_div_eps`), and the joint Markov oracle kernel `rlfdOracleKernel`.
- [`MirrorDescentRegret.lean`](Papers/arxiv_2505_21639/MirrorDescentRegret.lean): **Lemma 4** (`lemma:Gap`: `minmaxGap_ergodicAvg_le`), Euclidean and KL Bregman divergences, box-projection and simplex entropic mirror steps, exponential-quadratic inequalities (constants $3/5$ and $3/4$), and deterministic regret bounds.
- [`MirrorDescentConvergence.lean`](Papers/arxiv_2505_21639/MirrorDescentConvergence.lean): stochastic mirror descent rollout measure `smdRolloutMeasure`, ghost-iterate martingale analysis via `MeasureTheory.integral_compProd`, **Theorem 3** (`theorem:SMDconvergence`: `expected_minmaxGap_smdOutput_le` at centered initialization and `expected_minmaxGap_smdOutput_arbitrary_x0_le`), and near-boundary initialization counterexample (`exists_boundary_init_minmaxGap_gt`).
- [`ConvergenceAndApprentice.lean`](Papers/arxiv_2505_21639/ConvergenceAndApprentice.lean): **Algorithm 1** (SMD-RLfD, `alg:our_alg`: `rlfdSMDIterates`, `rlfdSMDOutput`, `rlfdSMDRolloutMeasure`), **Theorem 2** (`theorem:algconvergence`: `isExpectedEpsApproxRLfDSolution_rlfdSMDOutput`, `rlfdHorizonThreshold_le`, $\alpha = 0$ complexity reduction `rlfdHorizonThreshold_alpha_zero_le`), **Proposition 4** (`prop:epsilonapproxOptimality`: `expected_ioAL_suboptimality_le_of_isExpectedEpsApproxRLfDSolution`), and a concrete non-degenerate `Fin 2 × Fin 2` joint non-vacuity witness (`exists_nontrivial_rlfd_end_to_end_witness`).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled preprint of Mauricio Junca and Esteban Leiva, *"Apprenticeship learning with prior beliefs using inverse optimization"* (`arXiv:2505.21639v2`, DOI: `10.1007/s10994-026-07019-9`), together with the compiling Lean 4 counterexamples and sharp repaired statements formalized in `Papers/arxiv-2505.21639/`.

---

### 1. Corollary 1 (`cor:optimalExpert`, `main.tex` lines 286–288): Omission of Minimum-Distance Projection Condition in the "if and only if" Clause

- **Compiled statement**: Sentence 1 states that $(c_A, u_A)$ is an optimal solution of $\mathrm{IRL\text{-}IO}_{\mathrm{proj}}$ (`eq:IRL-IOproj`) *if and only if* $\pi_E$ is optimal for $\mathrm{RL}_{c_A}$ and $u_A = V^*_{c_A}$, while Sentence 2 adds that $c_A$ is the closest cost to $\hat{c}$ in $\Theta^{\mathrm{inv}}(\mu_{\pi_E})$.
- **Discrepancy**: Being optimal for $c_A$ with $u_A = V^*_{c_A}$ characterizes *feasibility* in `eq:IRL-IOproj` (equivalently $c_A \in \Theta^{\mathrm{inv}}(\mu_{\pi_E})$ and $u_A = V^*_{c_A}$), not optimality: any other feasible cost $c_A \in \Theta^{\mathrm{inv}}(\mu_{\pi_E})$ farther from $\hat{c}$ satisfies the right-hand side of Sentence 1 without minimizing $\Vert c - \hat{c}\Vert_2^2$.
- **Counterexample**: `Papers.arxiv_2505_21639.exists_optimal_for_cA_not_isIRLIOProjOptimal` (`InverseOptAndAL.lean`) constructs a concrete two-state, two-action (`Bool`, `Bool`) MDP satisfying all standing assumptions (`IsMDPTransitionKernel`, `IsProbDist ν₀`, `∀ s, 0 < ν₀ s`, `γ = 1/2`, `C = Metric.closedBall 0 1`, `IsOptimalPolicy P ν₀ γ c πE`, `cHat ∈ C`, `cA ∈ C`, `IsOptimalPolicy P ν₀ γ cA πE`, `uA = optNormValueFun P γ cA`) where `¬ IsIRLIOProjOptimal`.
- **Repaired characterization**:
  - Feasibility equivalence: `isIRLIOFeasible_occupancyMeasure_iff`.
  - Optimality equivalence (adding the projection condition $\forall c' \in \Theta^{\mathrm{inv}}(\mu_{\pi_E}),\; \Vert c_A - \hat{c}\Vert_2 \le \Vert c' - \hat{c}\Vert_2$): `isIRLIOProjOptimal_occupancyMeasure_iff`, together with existence and uniqueness on closed convex $\mathcal{C}$ (`existsUnique_isIRLIOProjOptimal`).

---

### 2. Proposition 3 (`prop:suboptimalexpert`, `main.tex` lines 297–299): Omission of the $c$-Block First-Order KKT Condition in the Reverse Direction

- **Compiled statement**: States that $(c_A, u_A)$ is an optimal solution of $\mathrm{IO\text{-}AL}_\alpha$ (`eq:IO-AL`) *if and only if* there exists a policy $\pi_A \in \Pi_0$ optimal for $\mathrm{RL}_{c_A}$ with $u_A = V^*_{c_A}$.
- **Discrepancy**: For any cost $c_A \in \mathcal{C}$ in a finite discounted MDP, an optimal policy $\pi_A$ for $\mathrm{RL}_{c_A}$ and its optimal value function $u_A = V^*_{c_A}$ always exist, so the right-hand side holds for *every* $c_A \in \mathcal{C}$ regardless of whether $c_A$ minimizes the regularized objective $\alpha\Vert c - \hat{c}\Vert_2^2 + \rho_c(\pi_E) - \rho^*_c$. The reverse direction requires the first-order variational inequality for the $c$-block:
  $$\forall c' \in \mathcal{C},\quad \langle 2\alpha(c_A - \hat{c}) + \mu_{\pi_E} - \mu_{\pi_A},\; c' - c_A\rangle \ge 0.$$
- **Counterexample**: `Papers.arxiv_2505_21639.exists_optimalPolicy_optValue_not_isIOALOptimal` (`InverseOptAndAL.lean`) constructs a concrete two-state, two-action (`Bool`, `Bool`) MDP satisfying all standing assumptions (`C = Metric.closedBall 0 1`, `α = 1`, `cHat ∈ C`, `cA ∈ C`, `IsOptimalPolicy P ν₀ γ cA πA`, `uA = optNormValueFun P γ cA`) where `¬ IsIOALOptimal`.
- **Repaired characterization**:
  - Forward implication (including the variational inequality): `IsIOALOptimal.exists_isOptimalPolicy_and_value`.
  - Sharp KKT equivalence: `isIOALOptimal_occupancyMeasure_iff`.

---

### 3. Lemma 1 (`lemma:cu_grad`, `main.tex` lines 411–414, 782–796) and Theorem 2 (`theorem:algconvergence`, line 483): Missing Square on $|S||A|$ in the Second-Moment Bound

- **Compiled statement**: Lemma 1 asserts that the primal $(c, u)$ gradient estimator $\tilde{g}^{(c, u)}$ (`eq:gradCU`, `main.tex` lines 404–408) satisfies $\mathbb{E}[\Vert \tilde{g}^{(c, u)}\Vert_2^2] \le v^{(c, u)}$ with
  $$v^{(c, u)}_{\mathrm{paper}} = 64\alpha^2 |S||A| + 8 + \frac{4(1 + \gamma^2)}{(1 - \gamma)^2},$$
  and Theorem 2 propagates this to an $\alpha$-branch iteration complexity of $\mathcal{O}(\alpha^2 |S|^3 |A|^2 / \epsilon^2)$.
- **Discrepancy**: In the single-coordinate importance-sampling estimator (`eq:gradCU`, `main.tex` lines 404–408), the $c$-block entry is $|S||A| \cdot 2\alpha(c_t(s, a) - \hat{c}(s, a)) e^{(s, a)} + e^{(s_E, a_E)} - e^{(s_t, a_t)}$. When taking the squared $\ell_2$-norm and averaging over $(s, a) \sim \mathrm{Unif}(S \times A)$, the prefactor $|S||A|$ is squared to $(|S||A|)^2$ (line 783 drops one factor of $|S||A|$, with lines 785 and 794–796 propagating $32|S||A|\alpha^2$ to $64\alpha^2 |S||A|$), giving
  $$v^{(c, u)} = 64\alpha^2 (|S||A|)^2 + 8 + \frac{4(1 + \gamma^2)}{(1 - \gamma)^2}.$$
  Consequently, for $\alpha > 0$, the first branch of the iteration complexity in Theorem 2 scales as $\mathcal{O}(\alpha^2 |S|^3 |A|^3 / \epsilon^2)$ (while still collapsing to $\mathcal{O}(|S||A| / ((1 - \gamma)^2 \epsilon^2))$ when $\alpha = 0$).
- **Counterexample**: `Papers.arxiv_2505_21639.not_isBoundedEstimator_cuGradEst_paperBound` (`GradientEstimators.lean`) constructs a concrete 3-state, 2-action (`Fin 3 × Fin 2`) MDP with $\gamma = 1/2$, $\alpha = 10$, $\hat{c} \equiv -1$, $c_t \equiv 1$, and uniform $\mu_E = \mu_t$, proving $\mathbb{E}[\Vert \tilde{g}^{(c, u)}\Vert_2^2] > v^{(c, u)}_{\mathrm{paper}}$, so `¬ IsBoundedEstimator ... (cuVarBoundPaper S A γ α)`.
- **Repaired statements**: `isBoundedEstimator_cuGradEst` (`GradientEstimators.lean`) proves the corrected bound `cuVarBound S A γ α`, and `rlfdHorizonThreshold_le` / `isExpectedEpsApproxRLfDSolution_rlfdSMDOutput_of_poly_bound` (`ConvergenceAndApprentice.lean`) establish the resulting Theorem 2 guarantee.

---

### 4. Theorem 3 (`theorem:SMDconvergence`, `main.tex` lines 864–916) and Algorithm 1 (`alg:our_alg`, line 440): Unstated Centered Initialization Hypothesis

- **Compiled statement**: Algorithm 1 takes an arbitrary initial point $((c_0, u_0), \mu_0)$ (written in `main.tex` line 440 as $((c_0, u_0), \mu_0) \in \mathbb{B}_1^{|S||A|} \times \Delta^{|S||A|}$, eliding the $\times \mathbb{B}_1^{|S|}$ factor for $u_0$), and Theorem 3 states that with $\eta^x = \epsilon / (4 v^x)$, $\eta^y = \epsilon / (4 v^y)$, and $T \ge \max\{\frac{16 n b^2}{\epsilon \eta^x}, \frac{8 \log m}{\epsilon \eta^y}\}$, the averaged iterate satisfies $\mathbb{E}[\mathrm{Gap}(\bar{z})] \le \epsilon$.
- **Discrepancy**: Step `(iv)` in the proof (`main.tex` line 913) bounds $\sup_{y \in \Delta^m} D_{\mathrm{KL}}(y \Vert y_0) \le \log m$, which holds when $y_0$ is the uniform distribution on $\Delta^m$ and fails arbitrarily badly for general $y_0 \in \Delta^m$ (including strictly positive near-boundary $y_0$). In addition, the two-sided exponential-quadratic bounds for the simplex step ($\le \frac{3}{5} s^2$ on $|s| \le 1/2$ and $\le \frac{3}{4} s^2$ on $|s| \le 1$) contribute $\frac{27}{80}\epsilon$ instead of $\frac{1}{4}\epsilon$, which is absorbed cleanly under centered box initialization $x_0 = 0$ (where $V_0(x) \le \frac{1}{2} n b^2$, yielding $(\frac{1}{16} + \frac{1}{4} + \frac{1}{4} + \frac{27}{80})\epsilon = \frac{9}{10}\epsilon \le \epsilon$).
- **Counterexample**: `Papers.arxiv_2505_21639.exists_boundary_init_minmaxGap_gt` (`MirrorDescentConvergence.lean`) constructs a smooth linear convex-concave min-max problem on $\mathbb{B}_1^1 \times \Delta^2$ with zero-noise estimators and a strictly positive near-boundary initialization $y_0 \in \Delta^2$ ($\forall j, 0 < y_0(j)$) for which the Theorem 3 step sizes and horizon $T$ yield $\mathbb{E}[\mathrm{Gap}(\bar{z})] > \epsilon$.
- **Repaired statements**:
  - `expected_minmaxGap_smdOutput_le` (`MirrorDescentConvergence.lean`): proves $\mathbb{E}[\mathrm{Gap}(\bar{z})] \le \epsilon$ at centered initialization $(0, \mathrm{Unif}(\Delta^m))$ under the exact `16` and `8 log m` horizon constants.
  - `expected_minmaxGap_smdOutput_arbitrary_x0_le` (`MirrorDescentConvergence.lean`): proves $\mathbb{E}[\mathrm{Gap}(\bar{z})] \le \frac{87}{80}\epsilon$ for arbitrary $x_0 \in \mathbb{B}_b^n$ with $y_0 = \mathrm{Unif}(\Delta^m)$ (and `expected_minmaxGap_smdOutput_general_le` gives the exact Bregman-divergence formula).
