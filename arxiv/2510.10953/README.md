# Distributionally Robust Optimization for Chemotherapy Scheduling under Asymmetric and Multi-Modal Uncertainty (`arXiv:2510.10953`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qing Zhu, Xian Yu, and Yu-Li Huang, *"Distributionally Robust Optimization
for Chemotherapy Scheduling under Asymmetric and Multi-Modal Uncertainty"* (`arXiv:2510.10953`).

All definitions, lemmas, propositions, theorems, algorithms, benchmark properties, and Mayo Clinic
verification results in `Papers/arxiv-2510.10953/` live strictly inside
`namespace Papers.arxiv_2510_10953` and are verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *Distributionally Robust Optimization for Chemotherapy Scheduling under Asymmetric and Multi-Modal Uncertainty*
- **Author(s)**: Qing Zhu, Xian Yu, Yu-Li Huang
- **Copyright**: Copyright © 2025 Qing Zhu, Xian Yu, Yu-Li Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10953 (`arXiv:2510.10953v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and companion documentation are an AI-generated mathematical adaptation of the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Verified scope**: All analytical theorems, propositions, corollaries, exact-algorithm optimality
  theorems, clustering heuristic descent guarantees, sensitivity monotonicity results, and Mayo
  Clinic parameter/override calculations in `main.tex` are
  formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope exclusions (empirical experiments)**: Monte Carlo runtime benchmarks, synthetic Gamma /
  empirical histogram simulation plots (`Sections 5–6`, `Appendix B`), and solver timings from
  external optimization runs are non-theorem empirical evaluations and are not part of the formal
  proofs.

### Formalization Notes

The following compiled mathematical statements and proofs in `main.tex`
(`arXiv:2510.10953`) have minor repairable discrepancies that are accompanied by compiling
counterexamples and repaired theorems in `namespace Papers.arxiv_2510_10953`:

1. **Inner dual strong duality over compact supports (`thm: dual of Pi`, Section 2, `main.tex:398`)**
   - *Source statement*: States strong duality for $\Pi_l(t_g)$ under Assumption 1
     (`ass: feasible assumption`) over a general support $\Xi$ by citing Proposition 2.1 of
     Natarajan, Sim, and Uichanco (2018), which establishes moment-set feasibility on $[0, \infty)$.
   - *Counterexample & repair*: Assumption 1 alone does not ensure feasibility on an arbitrary
     compact interval $\Xi = [a, b]$. For $(m, \sigma, s) = (10, 10, 0)$ (which satisfies
     Assumption 1) and $\Xi = [0, 15]$, Popoviciu-type variance bounds force the ambiguity set $U_l$
     on $[0, 15]$ to be empty while the dual objective is unbounded below
     (`Papers.arxiv_2510_10953.modeAmbiguitySet_Icc_empty_witness` in `InnerDuality.lean`).
     Infimal strong duality holds unconditionally on $[0, \infty)$ under Assumption 1
     (`Papers.arxiv_2510_10953.innerModeCost_eq_sInf_piDualObj_Ici`), and strong duality with
     dual attainment holds on general supports $\Xi$ under Isii's moment-cone interiority condition
     (`Papers.arxiv_2510_10953.exists_piDual_eq_innerModeCost_of_interior`).

2. **Dual attainment at the piece-5 boundary corner (`thm:thm1`, Appendix A.3, `main.tex:3490-3919`)**
   - *Source statement*: Treats dual attainment in Case 2c uniformly alongside interior parameter
     regimes.
   - *Counterexample & repair*: On $[0, \infty)$ when $s = (\sigma^2 - m^2)/(\sigma^2 + m^2)$ and
     $t = m + m(1 + s)/(1 - s)$ with $b + q > 0$, the auxiliary parameter $d$ vanishes: the primal
     supremum is attained by `twoPointModeMeasure m σ s` and infimal strong duality holds, whereas
     no finite dual multiplier quadruple $(\gamma, \nu, \kappa, \zeta)$ attains the infimum. For
     $(m, \sigma, s, b, q, t) = (10, 10, 0, 20, 30, 20)$, $\Pi_l(20) = 200$ while every
     dual-feasible solution has objective strictly exceeding `200`
     (`Papers.arxiv_2510_10953.piDual_not_attained_Ici_boundary_witness` in
     `ClosedFormInner.lean`). Finite dual attainment is established unconditionally on $[0, \infty)$
     away from that single corner
     (`Papers.arxiv_2510_10953.exists_piDual_eq_innerModeCost_Ici_of_not_boundary`), and infimal
     strong duality holds globally (`Papers.arxiv_2510_10953.innerModeCost_eq_sInf_piDualObj_Ici`).

3. **Differentiability and stationary-point dichotomy (`thm:convexity`, Section 3.1, `main.tex:564-566`, `4207-4209`; `algo:theorem2`, `main.tex:760-782`)**
   - *Source statement*: Asserts that every piece $f_{li}$ is differentiable on $\mathcal{T}_{li}$
     so that $\Pi(t_g)$ is differentiable on the interior of each refined cell $\mathcal{T}_j$, and
     that non-endpoint minimizers are smooth stationary points where $\mathrm{d}\Pi/\mathrm{d}t_g = 0$.
   - *Counterexample & repair*: At the lower semivariance boundary $s_l = (\sigma_l^2 - m_l^2)/
     (\sigma_l^2 + m_l^2)$, piece $f_{l5}$ has a square-root absolute-value term creating a
     nondifferentiable kink inside $\mathcal{T}_{l5}$ at $t = m_l + m_l(1+s_l)/(1-s_l) > b_{l4}$.
     For $(m, \sigma, s, b, q, T) = (10, 10, 0, 20, 30, 30)$, $t = 20 \in (15, 30)$ is the unique
     global minimizer on $[0, 30]$, is not an endpoint or piece breakpoint, and fails to have a
     derivative (`Papers.arxiv_2510_10953.piece5_kink_not_differentiable_minimizer_witness` in
     `OptimalityAnalysis.lean`). Theorem 4 is proved via exact convex subgradient KKT conditions
     (`Papers.arxiv_2510_10953.thm_convexity_kkt`), and the optimality dichotomy / Algorithm 1
     candidate set explicitly includes those boundary kinks alongside endpoints, breakpoints, and
     smooth stationary points (`Papers.arxiv_2510_10953.thm_convexity_dichotomy`,
     `Papers.arxiv_2510_10953.algo_theorem2_exact_min`).

4. **Horizon condition for $t_g^* = T$ (`prop:parameter analysis pieces`, Section 3.1, `main.tex:603-610`, `4246-4293`)**
   - *Source statement*: States that $2b/(b + q) \le \sum_{l:x_{lg}=1} p_l H_l(T)$ implies
     $t_g^* = T$ without specifying $T \ge \max_{l:x_{lg}=1} b_{l4}$ and $S_l(T) > 0$.
   - *Counterexample & repair*: Without $T \ge b_{l4}$, the algebraic expression for $H_l(T)$ can
     exceed $2b/(b+q)$ while $T$ lies in piece 3 and is not a minimizer. For
     $(m, \sigma, s, b, q, T) = (9, 8, 0, 11, 10, 417/46)$, $T < b_4 = 27/2$, $S(T) > 0$, and
     $2b/(b+q) = 22/21 \le 7616/6975 = H(T)$, yet $\Pi(9) = 84 < 84 + 3/92 = \Pi(T)$
     (`Papers.arxiv_2510_10953.prop_parameter_analysis_T_lt_b4_counterexample` in
     `ParameterRegimes.lean`). `Papers.arxiv_2510_10953.prop_parameter_analysis_T` explicitly
     requires `∀ l, x l = true → innerBreakpoint4 (m l) (s l) ≤ T` and
     `∀ l, x l = true → 0 < piece5SVal (m l) (σ l) (s l) T`.

5. **Asymptotic proof steps and boundary for $q \to +\infty$ (`coro:parameter`, Section 3.1, `main.tex:740-742`, Appendix A.6, `4312-4353`)**
   - *Source statement*: Appendix A.6 writes $A_l'(\Delta) < 0$ while minimizing $A_l(\Delta)$ at
     the interior point $\Delta^* = 2\Delta_l^{\min}$, reverses an inequality in showing
     $H_l(T) \ge 0$, and concludes $t_g^* = T$ as $q \to +\infty$ from $2b/(b+q) \to 0$ and
     $H_l(T) \ge 0$.
   - *Counterexample & repair*: Although $H_l(T) \ge 0$ holds unconditionally
     (`Papers.arxiv_2510_10953.piece5HVal_nonneg`), obtaining $2b/(b+q) \le \sum p_l H_l(T)$ for
     $b > 0$ and large $q$ requires $\sum p_l H_l(T) > 0$: at the boundary
     $s = (\sigma^2 - m^2)/(\sigma^2 + m^2)$ with $T \ge m + m(1+s)/(1-s)$, $H(T) = 0$. For
     $(m, \sigma, s, b, T) = (10, 10, 0, 1, 30)$, $\Pi(20) = 10 < 20 = \Pi(30)$ for every $q \ge 0$
     (`Papers.arxiv_2510_10953.coro_parameter_large_q_boundary_counterexample` in
     `ParameterRegimes.lean`). `Papers.arxiv_2510_10953.coro_parameter_large_q` assumes
     $\sum p_l H_l(T) > 0$, and `Papers.arxiv_2510_10953.coro_parameter_large_q_of_not_corner`
     derives it whenever at least one positively weighted active mode avoids that corner regime.

6. **Span upper bound midpoint condition (`prop:upper bound`, Section 3.3, `main.tex:1268-1274`, Appendix A.8, `4437-4465`)**
   - *Source statement*: Minimizes $\Omega_g(t_g)$ over $t_g \in \mathcal{T} = [0, T]$ by evaluating
     at the midpoint $t_g = (m_{\min}(g) + m_{\max}(g))/2$ without stating
     $(m_{\min}(g) + m_{\max}(g))/2 \in [0, T]$.
   - *Counterexample & repair*: When $T < (m_{\min}(g) + m_{\max}(g))/2$, the bound can fail: for a
     single active mode with $(m, \sigma, s, b, q, T, \rho) = (100, 1, 0, 0, 10, 10, 0)$, every
     $t \in [0, 10]$ incurs $\Omega_g(t) \ge 900$ while the midpoint formula evaluates to `10`
     (`Papers.arxiv_2510_10953.not_sInf_le_span_upperBound_of_T_lt_midpoint_witness` in
     `GroupBounds.lean`). `Papers.arxiv_2510_10953.sInf_groupWorstCaseCost_le_span_upperBound`
     includes the midpoint condition explicitly, and
     `sInf_groupWorstCaseCost_le_span_upperBound_of_mem_Icc` derives it whenever all active mode
     means lie in $[0, T]$.

7. **Misspecified moment bounds and dual signs (`app:mmadro_mis`, Appendix C, `main.tex:4534-4563`)**
   - *Source statement*: Writes $s_l(1 - \delta) \le \dots \le s_l(1 + \delta)$ in Eq. (19) and uses
     $(1 - \delta)$ in both positive and negative dual multiplier terms of Eq. (20).
   - *Counterexamples & repair*: When $s_l < 0$ and $\delta > 0$ (e.g., Mayo Clinic type 7 with
     $s = -0.25$ and $\delta = 0.2$), $s_l(1 + \delta) < s_l(1 - \delta)$ forces the verbatim
     ambiguity set to be empty (`Papers.arxiv_2510_10953.misModeProbSet_empty_of_neg_s_mayo` in
     `MisspecifiedDRO.lean`); and for $(m, \sigma, s, \delta) = (10, 2, 0.25, 0.2)$ on
     $\xi = (7, 10, 15)$ with $(b, q, t) = (1, 1, 10)$, the verbatim Eq. (20) dual objective admits
     a feasible value $-4/5 < 1 \le \text{primal}$, violating weak duality
     (`Papers.arxiv_2510_10953.eq20_weak_duality_counterexample`). Ordering the endpoints via
     `min (s * (1 - δ)) (s * (1 + δ))` and `max (s * (1 - δ)) (s * (1 + δ))` and pairing
     upper/lower constraints with $(1 + \delta)$ and $(1 - \delta)$ restores nonemptiness and
     strong LP duality (`Papers.arxiv_2510_10953.misInnerPrimalCostRepaired_eq_sInf_dualObj`,
     `Papers.arxiv_2510_10953.mayoClinic_type7_misRepaired_nonempty`).

## Module Map

| Module | Content | Source correspondence |
| :--- | :--- | :--- |
| `Papers.arxiv_2510_10953` | Top-level umbrella re-export | Full paper |
| `Basic` | Newsvendor cost, semivariance parameters, Assumption 1, Prop. 2.1 feasibility | Sec. 2, App. A.1–A.3 |
| `Formulation` | Variation-distance $\Delta_g$, multimodal $\Theta_g$, minimax model, Mayo Table 1 witness | Table 1, Sec. 2 |
| `InnerDuality` | Inner dual (`thm: dual of Pi`), split dual, Isii conic duality, compact counterexample | Sec. 2, App. A.1 |
| `GroupDuality` | Group LP strong duality (`thm:dual of Omega`), monolithic SIP (Eq. 9) | Sec. 2, App. A.2 |
| `ClosedFormPieces` | Pieces $f_{l1}$–$f_{l5}$, dual/primal lemmas, $C^0$/$C^1$ & convexity | Sec. 3, App. A.3 |
| `ClosedFormCases` | Case-by-case closed form for $t \le b_4$ (Cases 1, 2a, 2b) | App. A.3 |
| `ClosedFormInner` | Case 2c, Theorem 3 (`thm:thm1`), global strong duality, corner non-attainment witness | Sec. 3, App. A.3 |
| `OptimalityAnalysis` | Subgradient KKT (`thm:convexity`), candidate dichotomy, kink counterexample | Sec. 3.1, App. A.4 |
| `ParameterRegimes` | Boundary rules (`prop:parameter analysis pieces`), asymptotics (`coro:parameter`), witnesses | Sec. 3.1, App. A.5–A.6 |
| `BreakpointRefinement` | Refined breakpoint cells $\mathcal{T}_j$, piecewise constancy, Lipschitz continuity | Sec. 3.2 |
| `ExactSubproblems` | Algorithm 1 (`algo:theorem2`), `fig:schematic` (`schematic.png`), Algorithm 3 (`algo:eq14 algo1`) | Sec. 3.2 |
| `ExactAlgorithms` | Set partitions (`Finpartition`), Bell count `Nat.bell L`, Algorithms 2 & 4 | Sec. 3.2 |
| `GroupBounds` | Span lower & upper bounds (`prop:lb`, `prop:upper bound`), midpoint witness, Mayo verification | Sec. 3.3, App. A.7–A.8 |
| `ClusteringHeuristics` | K-Means WCSS & K-Medoids generalized Voronoi descent, CVT, Mayo verification | Sec. 4 |
| `BenchmarksAndSensitivity` | SAA & discretized SIP bounds, $\rho$-monotonicity, MM vs MMA separation, overrides | Sec. 5–6, Table 11 |
| `MisspecifiedDRO` | App. C verbatim counterexamples, repaired ambiguity set & strong LP duality | App. C |
