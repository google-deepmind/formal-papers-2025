# Online Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, propositions, and dynamic regret analysis in:

> Ning Qi, Yousuf Baker, Bolun Xu, *Online Convex Optimization for Coordinated Long-Term and
> Short-Term Isolated Microgrid Dispatch*, `arXiv:2507.02636v2`
> (DOI: https://doi.org/10.1016/j.apenergy.2026.127725, *Applied Energy*, vol. 412, 127725, 2026).

All valid models, Proposition 1, Appendix A, Appendix B component bounds, and un-substituted
overall regret bounds are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Literal Theorem 1 does not hold as stated and is formally
refuted under those same axioms, alongside stepsize-rescaled sublinear recovery; see
**Formalization Notes** below.

## Source & Attribution

- **Title**: *Online Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch*
- **Author(s)**: Ning Qi, Yousuf Baker, Bolun Xu
- **Copyright**: Copyright © 2025 Ning Qi, Yousuf Baker, Bolun Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02636 (`arXiv:2507.02636v2`); DOI: https://doi.org/10.1016/j.apenergy.2026.127725; Applied Energy, vol. 412, 127725, 1 June 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled mathematical content formalized**:
  - Section III (`OCO.tex:163–235`): Oracle Multi-Period Economic Dispatch (OED, Eq. (1)),
    Convex Hull Reformulation (Eq. (2)), Single-Period Economic Dispatch (SED, Eq. (3)), and
    **Proposition 1** (Solution Equivalence).
  - Section IV (`OCO.tex:246–366`): Online SoC Reference Learning via Gaussian kernel regression
    (Eqs. (4)–(5)), Trajectory-Guided Single-Period Economic Dispatch (TED, Eq. (6)), adaptive
    virtual-queue-based OCO with expert tracking (Eq. (7), Algorithm 1), and **Theorem 1**:
    formal refutations of the literal fixed-gradient-bound / unrescaled-stepsize statement
    alongside stepsize-rescaled regret recovery under `0 < c_θ < c` and `c + c_θ < 1`.
  - Appendix A (`OCO.tex:571–578`): Equivalence between long-term trajectory tracking and
    explicit time-coupling constraints (Eq. (11)).
  - Appendix B (`OCO.tex:581–737`): Four-component dynamic regret decomposition
    (Eqs. (12a)–(12b)), convex hull approximation error (Eq. (13)), OCO dynamic regret (with
    explicit `1 + G^2` and `s`-rescaled dependence, Eqs. (14)–(28)), tracking penalty error,
    optimality gap, and un-substituted combined bound (`OCO.tex:735–737`).
- **Non-theorem sections**: Section V (`OCO.tex:372–556`, Alaska microgrid MATLAB/Gurobi numerical
  case studies) and Section VI (`OCO.tex:557–568`, prose conclusion) contain empirical simulation
  tables/plots and discussion prose with no additional mathematical theorems.

## Formalization Notes

Several discrepancies were identified in `OCO.tex`
(`arXiv:2507.02636v2`): literal Theorem 1 (`OCO.tex:294, 315–332`) does not hold as stated
(requiring stepsize rescaling and $c_\theta < c$, $c + c_\theta < 1$ to recover sublinear dynamic
regret), while the remaining component and index discrepancies are locally repairable:

- **Theorem 1 (Eqs. (8)–(9), `OCO.tex:294, 315–332`, `arXiv:2507.02636v2`) — Unsatisfiability of
  a `T`-independent subgradient bound**:
  The literal statement combining TED (Eq. (6), $f_t = \tilde{f}_t + \theta(h - \hat{h}_t)^2$),
  uniform subgradient bound Eq. (8) ($\|\partial f_t(x)\| \le J$ with `T`-independent `J`), and
  penalty schedule Eq. (9) ($\theta = \theta_0 T^c$) does not hold on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), as proved in
  `Papers.arxiv_2507_02636.erratum_theorem1_subgrad_incompatible_with_penalty`,
  `Papers.arxiv_2507_02636.erratum_theorem1_subgrad_incompatible_with_schedule`, and
  `Papers.arxiv_2507_02636.erratum_theorem1_witness_unsatisfiable_for_large_T`. On any fixed
  convex bounded-diameter domain $X$ with continuous non-constant LDES SoC $h$ and
  $\theta$-independent bounded $\tilde{f}_t$, the quadratic tracking penalty
  $\theta(h - \hat{h}_t)^2$ forces $\|\partial f_t\| = \Theta(\theta) = \Theta(T^c)$, so no
  `T`-independent constant $J$ can satisfy $\|\partial f_t(x)\| \le J$ for large `T` (concretely
  for all `T ≥ 5` on `[-1, 1]`).
- **Theorem 1 (Eqs. (9)–(10), `OCO.tex:315–332`, `arXiv:2507.02636v2`) — Failure of literal
  Algorithm 1 and literal regret exponents**:
  Allowing $J = \Theta(T^c)$ and $\gamma_0(T) \in (0, 1 / \sqrt{2 J(T)})$ while keeping
  Algorithm 1's unrescaled primal stepsize schedule $\alpha_{i,t} = \alpha_0 2^{i-1} / t^c$
  satisfies all standing TED hypotheses on `[-1, 1]` for every `T ≥ 1`
  (`Papers.arxiv_2507_02636.theorem1_literal_standing_nonvacuity`), yet is refuted on standard
  Lean axioms by `Papers.arxiv_2507_02636.theorem1_literal_schedule_refutation` (iterates
  oscillate across `[-1, 1]` for $\Omega(T)$ rounds, giving `dynamicRegret = T` and
  `ocoRegret = T * (1 + T^c)`),
  `Papers.arxiv_2507_02636.erratum_theorem1_oco_bound_superlinear_of_unrescaled` (unrescaled
  $\alpha_0$ gives $\Theta(T^{1+c})$ upper bounds),
  `Papers.arxiv_2507_02636.erratum_theorem1_rescaled_oco_bound_fails_for_c_ge_half` (even
  per-horizon optimized $\alpha_0$ remains $\Omega(T)$ for $c \ge 1/2$), and
  `Papers.arxiv_2507_02636.erratum_theorem1_exponent_counterexample` (the literal
  $\mathcal{O}(T^{1 - c/2})$ rate fails for every feature dimension $\iota > 0$).
  There are no downstream results depending on Theorem 1 (`OCO.tex:315–332`), as it is the final
  theorem of the paper; the literal scheduled bound in Eq. (10) is replaced by the uniform
  un-substituted Appendix B combined bound (`OCO.tex:735–737`) in
  `Papers.arxiv_2507_02636.theorem1_overall_regret_bound` and
  `Papers.arxiv_2507_02636.theorem1_overall_regret_bound_rescaled`, and sublinear regret is
  recovered under the modified schedule $\theta = \theta_0 T^{c_\theta}$ with $0 < c_\theta < c$,
  $c + c_\theta < 1$ and $1/s$-rescaled stepsizes in
  `Papers.arxiv_2507_02636.theorem1_rescaled_schedule_dynamic_regret`.

1. **Kernel regression exponent in Theorem 1 (`OCO.tex:328`, `arXiv:2507.02636v2`)**: Substituting
   the parameter schedule $S = S_0 T^c$ (Eq. (9), `OCO.tex:323`) into the kernel regression term
   $\mathcal{O}(T / S^{2/(4+\iota)})$ of the Appendix B combined bound (`OCO.tex:735–737`) gives
   $S_0^{-2/(4+\iota)} T^{1 - 2c/(4+\iota)}$ rather than $\mathcal{O}(T^{1 - c/2})$ in Eq. (10)
   (`OCO.tex:328`). For any positive input dimension $\iota > 0$ and $c \in (0, 1)$,
   $T^{1 - 2c/(4+\iota)} / T^{1 - c/2} \to +\infty$ as $T \to \infty$ (the exponent $1 - c/2$
   holds only at $\iota = 0$). Formalized via the counterexample
   `Papers.arxiv_2507_02636.erratum_theorem1_exponent_counterexample`, the $\iota = 0$ recovery
   `Papers.arxiv_2507_02636.theorem1_reduces_to_literal_at_dim_zero`, the stepsize-rescaled
   recovery `Papers.arxiv_2507_02636.theorem1_rescaled_schedule_dynamic_regret` and
   `Papers.arxiv_2507_02636.theorem1_rescaled_joint_nonvacuity_witness`, and the sublinearity
   theorems `Papers.arxiv_2507_02636.theorem1_rescaled_sublinear_of_sublinear_pathLength` and
   `Papers.arxiv_2507_02636.theorem1_rescaled_sublinear_of_const_comparator`.
2. **Target expert index in Appendix B (`OCO.tex:660–661`, `arXiv:2507.02636v2`)**: The line
   introducing Eq. (22) writes $i_0 = \lfloor \frac{1}{2} \log_2(1 + P_x / d(\mathcal{X}))
   \rfloor + 1 \in [N]$, whereas Eq. (9) (`OCO.tex:323`) sets $N = \lfloor \kappa \log_2(1 + T)
   \rfloor + 1$ with $\kappa \in [0, c]$. When $\kappa < 1/2$, this index can exceed $N$ (witnessed
   by `Papers.arxiv_2507_02636.erratum_reg9_expert_index_counterexample` at $\kappa = 1/4$,
   $T = 64$, $d = 2$, $P_x = 126$, where $N = 2$ and $\lfloor \frac{1}{2}\log_2(1 + P_x/d)\rfloor
   = 3$). Using $i_0 = \lfloor \kappa \log_2(1 + P_x / d(\mathcal{X})) \rfloor + 1 \le N$ yields
   Eq. (23) with exponents $1 - \kappa$ and $\kappa$
   (`Papers.arxiv_2507_02636.ocoRegret_explicit_le`).
3. **Dropped `+ 2` inside prior logarithm in Appendix B (`OCO.tex:682–685`, `arXiv:2507.02636v2`)**:
   Equation (26) (`OCO.tex:684`) bounds $\ln(1 / \rho_{i_0, 1})$ by
   $2 \ln(\lfloor \kappa \log_2(1 + P_x / d(\mathcal{X})) \rfloor)$, omitting $+ 2$ from
   $i_0 + 1 = \lfloor \kappa \log_2(1 + P_x / d(\mathcal{X})) \rfloor + 2$. This fails even when
   the floor equals $1$ (counterexample
   `Papers.arxiv_2507_02636.erratum_reg13_log_floor_counterexample` at $P_x = 14$, $d = 2$,
   $\kappa = 1/2$, $N = 2$). Retaining $+ 2$ gives a valid explicit bound
   (`Papers.arxiv_2507_02636.ocoRegret_explicit_le`) absorbed into
   $\mathcal{O}((1 + G^2)(T^c (1 + P_x)^{1 - \kappa} + T^{1 - c}(1 + P_x)^\kappa))$
   (`Papers.arxiv_2507_02636.ocoRegret_uniform_g_factor_le`) and into
   $\mathcal{O}(s(T^c (1 + P_x)^{1 - \kappa} + T^{1 - c}(1 + P_x)^\kappa))$ under stepsize
   rescaling (`Papers.arxiv_2507_02636.ocoRegret_rescaled_uniform_le`).
4. **Minor notation and index discrepancies (`OCO.tex:173, 229–234, 280, 302–303, 575, 628–655, 729`)**:
   - BES vs. LDES SoC indexing (`OCO.tex:173, 181`): Eq. (1d) writes
     $e_{t+1} = e_t + \eta^- b_t^- - b_t^+ / \eta^+$ whereas Eq. (1l) writes
     $h_t = h_{t-1} + \zeta^-(p_t^-) p_t^- - p_t^+ / \zeta^+(p_t^+)$; `OedFeasible` and
     `ReformCoupledFeasible` align both under 0-indexed `prevSoc` (`e_t` and `h_t` represent
     end-of-period-$t$ SoC from `eInit`/`hInit`).
   - Optimal bandwidth denominator (`OCO.tex:280`, Eq. (5c)): uses $N$ where Eq. (4)
     (`OCO.tex:263`) and Eq. (5d) (`OCO.tex:281`) use sample size $S$; formalized with $S$ in
     `ProbabilityTheory.optimalKernelBandwidth`.
   - Linear SED convexity (`OCO.tex:229–234`, Proposition 1): the literal SED objective in
     Eq. (3) is linear rather than strictly convex on non-singleton slices
     (`Papers.arxiv_2507_02636.prop_separation_linear_not_strictConvex_witness`); the
     formalization proves both the general strictly convex uniqueness theorem
     (`Papers.arxiv_2507_02636.prop_separation_strictConvex`) and exact uniqueness for the
     literal linear SED objective under strict economic merit order $0 < c^{\mathrm{d}} <
     c^{\mathrm{l}}$ (`Papers.arxiv_2507_02636.prop_separation_microgrid_unique_of_meritOrder`).
   - Appendix A summation index (`OCO.tex:575`, Eq. (11)): starting the substituted reference
     dispatch sum at $\tau = t$ from $h_{t-1}$ gives $\varphi (h_{t-1} - \hat{h}_{t-1})^2$, while
     substituting $\tau \in \{t+1, \dots, T\}$ from $h_t$ (with $\hat{h}_T = H_T$) gives
     $\varphi (h_t - \hat{h}_t)^2$; both identities are formalized in
     `Papers.arxiv_2507_02636.appendix1_terminal_tracking_eq` and
     `Papers.arxiv_2507_02636.appendix1_index_shift_eq`.
   - Algorithm 1 virtual-queue/surrogate evaluation and Appendix B intermediate algebra
     (`OCO.tex:302–303, 628–655, 729`): Eqs. (7b) and (7c) write
     $[g_{t-1}(\boldsymbol{x}_{i,t-1})]_+$ and $\partial f_{t-1}(\boldsymbol{x}_{i,t-1})$ while
     Eqs. (7d) and (27) and the regret proof in `Optimization.vqbOcoNextState` use the aggregate
     iterate $\boldsymbol{x}_{t-1}$ (`[g_{t-1}(\boldsymbol{x}_{t-1})]_+` and
     $\partial f_{t-1}(\boldsymbol{x}_{t-1})$); Eqs. (18)–(19) describe the vanished comparator
     queue term as nonnegative (it vanishes by comparator feasibility while the dropped iterate
     queue term is nonpositive); Eq. (20) omits the factor $\alpha_0$ (present in Eq. (23));
     Eq. (21) has a typographical sign flip in the telescoping line; and the Appendix B
     optimal-MSE equation (`OCO.tex:729`) writes $\mathbb{E}\|h_t^\dagger - \hat{h}_t\|^2$ where
     the Appendix B triangle-inequality step uses the regression error
     $\mathbb{E}\|\hat{h}_t - \tilde{h}_t\|^2$. All proofs in
     `Papers/arxiv_2507_02636/Defs.lean`, `Papers/arxiv_2507_02636/Regret.lean`, and
     `PaperLib.Optimization.OnlineConvex.DynamicRegret` carry the exact corrected expressions
     (note that the oscillation refutation `theorem1_literal_schedule_refutation` has all
     experts equal to $\boldsymbol{x}_{t-1}$ so both conventions coincide there).

## Module Map

### Paper Modules (`Papers/arxiv_2507_02636/`)

- `Papers/arxiv_2507_02636.lean`: Umbrella export module for `Papers.arxiv_2507_02636`.
- `Papers/arxiv_2507_02636/Defs.lean`: Microgrid OED, convex hull reformulation, SED, TED,
  Gaussian kernel SoC reference learning (bridged to `ProbabilityTheory.nadarayaWatsonEstimator`),
  parameter schedules (Eq. (9)), and Algorithm 1 rollout (bridged to `Optimization.vqbOcoRollout`).
- `Papers/arxiv_2507_02636/Separation.lean`: Proposition 1 (general separable decomposition,
  strictly convex uniqueness, microgrid specialization, and linear SED uniqueness under merit order
  $0 < c^{\mathrm{d}} < c^{\mathrm{l}}$) and Appendix A (telescoping equivalence of terminal
  contract and period-$t$ tracking penalties), plus concrete witnesses.
- `Papers/arxiv_2507_02636/Regret.lean`: Exact 4-term dynamic regret decomposition and
  Components (1)–(4) (convex hull approximation error, adaptive VQB-OCO regret with explicit
  `(1 + G^2)` and `1 / s`-rescaled bounds, KKT and variational tracking penalty bounds, and
  optimality gap with Lipschitz cost sensitivity and kernel regression RMSE scaling).
- `Papers/arxiv_2507_02636/Theorem1Refutation.lean`: Penalty/schedule subgradient
  incompatibility proofs (including sharp `T ≥ 5` witness on `[-1, 1]`), unrescaled and
  `c ≥ 1 / 2` OCO bound lower bounds, kernel-regression exponent counterexample for `ι > 0`,
  and rescaled sublinear asymptotic limit lemmas.
- `Papers/arxiv_2507_02636/Theorem1Bounds.lean`: Un-substituted overall regret bounds with
  all-`(T, M, θ, S)` non-vacuity witness, and stepsize-rescaled sublinear regret recovery for
  `θ = θ₀ T^{c_θ}` (`0 < c_θ < c`, `c + c_θ < 1`) with `∀ T ≥ 1` joint non-vacuity witness.
- `Papers/arxiv_2507_02636/Theorem1.lean`: Standing non-vacuity witness (`∀ T ≥ 1`) and dynamic
  oscillation refutation of literal Theorem 1 and Algorithm 1 under `T`-dependent `(J, γ₀)` and
  unrescaled primal stepsizes.

### Reusable Supporting Modules (`PaperLib/`)

- `PaperLib/NumericalAnalysis/Approximation/SecantError.lean`: Sharp $C^2$ secant and uniform
  piecewise-linear approximation bounds `(Z / 8) * h^2` and induced Hausdorff distance bounds
  between the convex hull of a $C^2$ graph and the convex hull of its sampled nodes.
- `PaperLib/Statistics/Nonparametric/KernelRegressionError.lean`: Exact global minimization of
  the bias–variance tradeoff $A\sigma^4 + B\sigma^{-\iota}$, optimal kernel bandwidth
  $\sigma^\star \propto S^{-1/(4+\iota)}$, optimal MSE/RMSE scaling
  ($S^{-4/(4+\iota)}$ and $S^{-2/(4+\iota)}$), $L^1$–$L^2$ probability RMSE bridge, and Gaussian
  kernel Nadaraya–Watson positivity and interval-invariance lemmas.
- Upstream `PaperLib` modules reused directly:
  `PaperLib.Optimization.OnlineConvex.DynamicRegret`,
  `PaperLib.Optimization.OnlineConvex.VirtualQueue`,
  `PaperLib.Statistics.Nonparametric.Regression`,
  `PaperLib.Statistics.TimeSeries.WeightedLLN`, and
  `PaperLib.Analysis.BoundedVariation.Polygonal.Basic`.
