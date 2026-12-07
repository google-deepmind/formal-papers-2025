# Asymptotic Behavior for a General Class of Spreading Models (`arXiv:2511.02437v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes, *"Asymptotic behavior for a general class of spreading models"*, `arXiv:2511.02437v1` (2025).

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2511_02437` and are exported by `Papers/arxiv_2511_02437.lean`.
- **Open conjecture & numerical trajectory plots**:
  - Section 3.3, Conjecture 1 — an open problem posed by the authors — is formalized as the closed predicate `ExponentialDecayConjecture : Prop` over all `n : ℕ`, `DispersionModel (Fin n)`, and solutions `y` (together with `HasExponentialDecay`, its implications for vanishing and $L^1$-integrability on $[0, \infty)$, `DispersionModel.mapEquiv`, and the universe-polymorphic equivalence `exponentialDecayConjecture_iff_fintype.{u}` across all finite vertex types `V : Type u`) in `IntegrabilityInterdependence.lean`; no theorem assumes it as an axiom.
  - Figures 10, 14, and 15 in Section 4 display numerical Euler/Runge–Kutta trajectory and parameter-sweep plots; for every underlying model in Section 4 and Appendix D (the 6-state heterogeneous rumor model, its alternative variant, and the 9-state coupled SIR–DK hybrid model), the rate tensors, Appendix D.3–D.4 $B_i$ matrices (`heteroRumorModel_rateMatrix_zero`–`five`, `sirDkModel_rateMatrix_zero`–`eight`), transition and dependency digraphs, global ODE solution existence on the open simplex (including for the paper's specified initial states), asymptotic stability, and state persistence/vanishing classifications — including $(0, 1]^6$ positive parameter coverage covering the $q = 1$ plot in Figure 14b (with `sirDkModel_transitionGraph_adj` additionally requiring $\alpha < 1$) — are proved analytically in `CoupledExamples.lean`.
- **Source notes**: Three localized mathematical discrepancies in `arXiv:2511.02437v1` (Appendix B Lemma 5, Section 3.2.4 Corollary 1 Case-1 initial-state and rate-magnitude sensitivity, and the Section 3.3.2 line-1154 subscript typo) are documented alongside compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_02437/Defs.lean` | Sections 2.1–2.2, 3.1 (Lemma 1), Appendix A & D.1 | Directed-graph preliminaries, Lemma 1 (`exists_isSink_and_isSource`), `DispersionModel`, `unitOutflowRate`, `outflow`, `inflow`, `netFlow`, `transitionGraph`, `dependencyGraph`, `rateMatrix`, `blockRateMatrix`, `DispersionModel.IsSolution` |
| `Papers/arxiv_2511_02437/TechnicalLemma.lean` | Appendix B (Lemma 5), Section 3.1 | `not_eventually_le_abs_of_hasDerivAt_add_of_tendsto_zero`, `tendsto_zero_of_hasDerivAt_add_of_tendsto_zero_of_tendsto`, `exists_lemma_limit_combi_counterexample`, `exists_tendsto_of_antitoneOn_Ici` |
| `Papers/arxiv_2511_02437/FlowConfinement.lean` | Sections 2.2.3, 3.1 (Lemmas 2–3), Appendix A & D.1 | Conservation laws, `isSolution_iff_matrix_ode`, Lemma 3 (`inflow_le_sum_transitionPredecessors_outflow`), Lemma 2 (`IsSolution.mem_Ioo`), global existence & uniqueness (`exists_isSolution_of_init`, `IsSolution.eqOn_Ici`) |
| `Papers/arxiv_2511_02437/AsymptoticStability.lean` | Sections 3.1 (Theorem 1), 3.2.1 (Remark 3), 3.2.3 (Lemma 4), Appendix A | Theorem 1 (`DispersionModel.asymptotic_stability`), sink persistence (`IsSolution.asymptoticLimit_pos_of_isSink`), Lemma 4 (`integrableOn_inflow_and_outflow`) |
| `Papers/arxiv_2511_02437/IntegrabilityInterdependence.lean` | Sections 3.2 (Def 8, Assumption 2, Theorems 2–3), 3.3 (Conjecture 1) | `IsVanishing`, `IsPersistent`, `IsDagMinus` (`isDagMinus_iff_forall_isCycle`), `DispersionModel.mapEquiv`, Theorem 2 (`integrableOn_of_isVanishing`), Theorem 3 (`isPersistent_iff_forall_dependencyGraph_adj_isVanishing`), `HasExponentialDecay`, `ExponentialDecayConjecture`, `exponentialDecayConjecture_iff_fintype` |
| `Papers/arxiv_2511_02437/CompleteCharacterization.lean` | Section 3.2.4 (Proposition 1, Corollary 1), Appendix A | `Digraph.acyclicKernel` bridge (`setOf_eq_reverse_acyclicKernel_of_forall_iff`), Proposition 1 (`IsSolution.exists_equivalent_dag_model`, `exists_equivalent_dag_model_of_acyclic_subdigraph`), Corollary 1 (`isPersistent_iff_acyclicKernel_reducedDependencyGraph`, `isPersistent_iff_acyclicKernel_sinkReducedDependencyGraph`, `asymptotic_characterization_eq_of_sinkReducedDependencyGraph_eq`), `mutualCycleModel` (initial-state & rate-magnitude sensitivity) |
| `Papers/arxiv_2511_02437/SelfCycleDecay.lean` | Section 3.3.1 (Figure 6) | `selfCycleModel`, `selfCycleTrajectory`, $1/(\alpha t)$ asymptotics (`tendsto_mul_selfCycleTrajectory_zero`), non-integrability, non-exponential decay, failure of `IsDagMinus` |
| `Papers/arxiv_2511_02437/ThreeCycleDecay.lean` | Section 3.3.2 (Figure 7), Appendix C (Lemma 6, Propositions 2–3) | Lemma 6 (`elementary_symmetric_two_le_sq_div_three`), `threeCycleModel`, `exists_threeCycleModel_isSolution_of_init`, Proposition 2 (`threeCycle_ode_tendsto_zero`, `threeCycleModel_tendsto_zero`), Proposition 3 (`threeCycle_ode_max_ge`, `threeCycleModel_exists_algebraic_lower_bound`), `threeCycleSymmTrajectory`, `diagonalThreeCycleModel` |
| `Papers/arxiv_2511_02437/CanonicalExamples.lean` | Sections 2.3, 3.2.2, 3.2.3 (Figure 3), 3.2.5, 3.2.6 (Figures 4–5), Appendix D.2 | `sirModel` & `dkModel` (ODE equivalence, $B_1$–$B_3$ and $B_1^*$–$B_3^*$ matrices, `IsDagMinus`, complete characterization), `symmetricNineModel` & `asymmetricNineModel`, `chenWangModel` |
| `Papers/arxiv_2511_02437/CoupledExamples.lean` | Sections 4.1 (Figures 8–9), 4.2 (Figures 11–13), Appendix D.3–D.4 | `heteroRumorModel` ($B_1$–$B_6$ matrices), `altHeteroRumorModel` (analytical proof of Figure 9b classification and failure of `IsDagMinus`), `sirDkModel` ($B_1$–$B_9$ matrices, graphs on $(0, 1]^6$, Figure 13 reduced DAG, complete characterization) |

## Formalization Notes

**Paper**: K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes, *"Asymptotic behavior for a general class of spreading models"*, `arXiv:2511.02437v1` (2025).

All declarations referenced below reside in `namespace Papers.arxiv_2511_02437` and verify under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Appendix B, Lemma 5 (`\label{lemma:limit_combi}`, `main.tex` lines 1864–1880)

#### Source statement and proof context
Lemma 5 considers functions $y, f, g : \mathbb{R}_{\ge 0} \to \mathbb{R}$ satisfying
$$\frac{dy}{dt} = f(t) + g(t), \qquad 0 < y(t) < 1, \qquad \lim_{t \to \infty} g(t) = 0,$$
with $f$ either everywhere non-negative or everywhere non-positive on $\mathbb{R}_{\ge 0}$, and concludes $\lim_{t \to \infty} f(t) = 0$ and $\lim_{t \to \infty} \frac{dy}{dt} = 0$.

In lines 1869–1879, the contradiction step assumes $\liminf_{t \to \infty} f(t) > 0$, obtaining $\varepsilon > 0$ and $n > 0$ with $f(t) > \varepsilon$ for all $t \ge n$, and integrates $y'(t) \ge \varepsilon / 2$ over $[T, T + 2 / \varepsilon]$ to contradict $0 < y < 1$. That argument establishes $\liminf_{t \to \infty} |f(t)| = 0$, whereas $\lim_{t \to \infty} f(t) = 0$ requires ruling out $\limsup_{t \to \infty} |f(t)| > 0$: narrow smooth spikes of summable area keep $0 < y(t) < 1$ bounded (and even convergent) while preventing $f(t)$ from tending to $0$.

#### Formalized counterexample and adjusted formulation (`Papers/arxiv_2511_02437/TechnicalLemma.lean`)
- **Valid `liminf` bound from the proof**: `not_eventually_le_abs_of_hasDerivAt_add_of_tendsto_zero` proves that $|f(t)|$ cannot remain bounded below by any $\varepsilon > 0$ on $[T_0, \infty)$.
- **Smooth counterexample to the literal statement**: `exists_lemma_limit_combi_counterexample` constructs smooth functions $y, f, g : \mathbb{R} \to \mathbb{R}$ satisfying $y'(t) = f(t) + g(t)$ and $0 < y(t) < 1$ for all $t \ge 0$, $\lim_{t \to \infty} g(t) = 0$, and $f(t) \ge 0$ for all $t \ge 0$, while $f(2\pi n) \ge (4\pi)^{-1} > 0$ for every $n \in \mathbb{N}$, giving a counterexample to $\lim_{t \to \infty} f(t) = 0$, $\lim_{t \to \infty} y'(t) = 0$, and $\lim_{t \to \infty} (f(t) + g(t)) = 0$.
- **Amended lemma and zero impact on Theorem 1**: `tendsto_zero_of_hasDerivAt_add_of_tendsto_zero_of_tendsto` and `tendsto_zero_of_hasDerivAt_sub_of_tendsto_zero_of_tendsto` prove $\lim_{t \to \infty} f(t) = 0$ and $\lim_{t \to \infty} y'(t) = 0$ under the additional condition that $\lim_{t \to \infty} f(t)$ exists in $\mathbb{R}$. At the sole call site in the paper (Theorem 1, `main.tex` line 482), $f(t) = -O_m(y(t)) = -y_m(t) \sum_{j=1}^N \beta^m_{mj} y_j(t)$ already has a finite limit as $t \to \infty$ because every coordinate $y_j(t)$ has already been shown to converge by line 472; thus Theorem 1 (`DispersionModel.asymptotic_stability` in `AsymptoticStability.lean`) holds under the exact hypotheses stated in the paper.

---

### 2. Section 3.2.4, Proposition 1 Case 1 & Corollary 1 (`\label{prop:equivalent_model}`, `main.tex` lines 853, 863–864, 880–881)

#### Source statement and proof context
In Proposition 1, given a model satisfying Assumptions 1 and 2 (`transitionGraph.IsAcyclic` and `IsDagMinus y`), the proof modifies the dependency graph $G = (V, E)$ into an acyclic dependency graph $G' = (V, E')$ while preserving the transition graph and asymptotic state classification. In Case 1 ($s'_C \in C$, lines 853 & 863–864), the proof removes all outgoing dependency edges from the persistent state $s'_C$ to turn $s'_C$ into a sink in $G'$. In Corollary 1 (`\label{cor:complete_char}`, lines 880–881), the second paragraph concludes that under Assumptions 1 and 2, the asymptotic characterization of every state is independent of the initial values $y_i(0) \in (0, 1)$ and the positive magnitudes of the $\beta$ coefficients.

Two subtleties arise when a dependency cycle's persistent successor lies inside the cycle itself ($s'_C \in C$):
1. In any dispersion model, a vertex is a sink in the dependency graph if and only if it is a sink in the transition graph (`DispersionModel.isSink_dependencyGraph_iff_isSink_transitionGraph`), because $\sum_{k \neq u} \beta^k_{um} = \beta^u_{um} \ge 0$. Hence, if $s'_C$ lies on a dependency cycle $C$, $s'_C$ is not a sink, so pure edge deletion cannot make $s'_C$ a dependency sink while keeping the identical transition graph; instead, rerouting outgoing dependencies of non-sink states preserves the transition graph and yields an equivalent model with an acyclic dependency graph.
2. When $s'_C \in C$ (for example, a symmetric mutual-annihilation cycle $1 \leftrightarrow 2$ feeding a sink $3$, with $\dot y_1 = -\alpha_1 y_1 y_2$, $\dot y_2 = -\alpha_2 y_2 y_1$, $\dot y_3 = (\alpha_1 + \alpha_2) y_1 y_2$), $\frac{d}{dt}(\alpha_2 y_1 - \alpha_1 y_2) = 0$, so which state in $\{1, 2\}$ persists and which vanishes depends on the sign of $\alpha_2 y_1(0) - \alpha_1 y_2(0)$. Varying either initial values $y(0)$ or rate magnitudes $(\alpha_1, \alpha_2)$ flips the outcome. By contrast, in Case 2 ($s'_C \notin C$) — and in particular in every concrete $\mathrm{DAG}^-$ model analyzed in Sections 3.2.5, 3.2.6, 4.1, and 4.2, where every dependency cycle has an edge to a sink — the reduced DAG is independent of $y(0)$ and rate magnitudes, so full initial-state and rate-magnitude invariance holds.

#### Formalized counterexample and adjusted formulations (`Papers/arxiv_2511_02437/CompleteCharacterization.lean`)
- **Impossibility of pure edge deletion in Case 1**: `not_isAcyclic_of_transitionGraph_eq_of_dependencyGraph_le_mutualCycleModel` proves that for the 3-state mutual-cycle model `mutualCycleModel α₁ α₂`, no model $M'$ with $M'.\mathrm{transitionGraph} = M.\mathrm{transitionGraph}$ and $M'.\mathrm{dependencyGraph} \le M.\mathrm{dependencyGraph}$ has an acyclic dependency graph.
- **Unconditional proof of Proposition 1**: `DispersionModel.IsSolution.exists_equivalent_dag_model` proves Proposition 1's existence claim unconditionally under `M.transitionGraph.IsAcyclic` by a three-layer rate redistribution (non-sink persistent states $\to$ vanishing states $\to$ sinks), while `DispersionModel.IsSolution.exists_equivalent_dag_model_of_acyclic_subdigraph` formalizes the Case-2 spanning-subgraph edge-deletion construction (`restrictDependencyGraph`).
- **Initial-state sensitivity witness when $s'_C \in C$**: `exists_mutualCycleModel_solutions_opposite_characterization` constructs `mutualCycleModel 1 1` on `Fin 3` (`transitionGraph` acyclic: $0 \to 2, 1 \to 2$; `dependencyGraph`: $0 \leftrightarrow 1$) together with two closed-form solutions `mutualCycleTrajectory` ($y(0) = (1/4, 1/2, 1/4)$) and `mutualCycleSwapTrajectory` ($y(0) = (1/2, 1/4, 1/4)$), both satisfying $y_i(0) \in (0, 1)$, $\sum_i y_i(0) = 1$, and `IsDagMinus`, such that state `0` vanishes and state `1` persists along the first trajectory whereas state `0` persists and state `1` vanishes along the second.
- **Rate-magnitude sensitivity witness from an identical initial state**: `exists_mutualCycleModel_same_support_same_init_opposite_characterization` pairs `mutualCycleModel 1 2` and `mutualCycleModel 2 1`, proving identical rate positivity support, identical acyclic transition graphs ($0 \to 2, 1 \to 2$), and identical dependency graphs ($0 \leftrightarrow 1$), while admitting closed-form solutions `mutualCycleRateTrajectory` and `mutualCycleRateSwapTrajectory` starting from the identical initial state $y_1(0) = y_2(0) = (1/3, 1/3, 1/3) \in (0, 1)^3$, both satisfying `IsDagMinus`, that swap which cycle state persists and which vanishes.
- **Amended Corollary 1**: `DispersionModel.IsSolution.isPersistent_iff_acyclicKernel_reducedDependencyGraph` and `DispersionModel.IsSolution.isPersistent_iff_acyclicKernel_sinkReducedDependencyGraph` prove that persistence coincides with membership in the canonical unique DAG kernel (`Digraph.acyclicKernel`), and `asymptotic_characterization_eq_of_common_dag`, `asymptotic_characterization_eq_of_dependencyGraph_eq_of_isAcyclic`, and `asymptotic_characterization_eq_of_sinkReducedDependencyGraph_eq` establish initial-state and positive rate-magnitude invariance whenever the cycle-breaking persistent successors induce a common reduced DAG (including whenever `sinkReducedDependencyGraph` is acyclic).

---

### 3. Section 3.3.2, Prose Rate Subscripts (`\label{example:3-cycle}`, `main.tex` line 1154)

#### Source context
In Section 3.3.2 (`main.tex` line 1154), the introductory sentence writes the nonzero rates of the four-state 3-cycle model with diagonal subscripts $\beta^1_{11} = \beta^4_{11} = \alpha_1$, $\beta^2_{22} = \beta^4_{22} = \alpha_2$, and $\beta^3_{33} = \beta^4_{33} = \alpha_3$, whereas the displayed ODE system `\eqref{eq:three_cycle}` (lines 1156–1160), Figure 7(b) (`\label{fig:dependency_graph_3cycle_example}`, lines 1202–1204), and Propositions 2 and 3 in Appendix C (lines 1903–1962) all correspond to the cyclic off-diagonal subscripts $\beta^1_{12} = \beta^4_{12} = \alpha_1$, $\beta^2_{23} = \beta^4_{23} = \alpha_2$, and $\beta^3_{31} = \beta^4_{31} = \alpha_3$.

#### Formalized comparison (`Papers/arxiv_2511_02437/ThreeCycleDecay.lean`)
`threeCycleModel` formalizes the cyclic rate specification ($\beta^1_{12} = \beta^4_{12} = \alpha_1$, $\beta^2_{23} = \beta^4_{23} = \alpha_2$, $\beta^3_{31} = \beta^4_{31} = \alpha_3$) matching `\eqref{eq:three_cycle}`, Figure 7, and Propositions 2–3. In addition, `diagonalThreeCycleModel` formalizes the literal diagonal-subscript rate specification from line 1154, and `diagonalThreeCycleModel_dependencyGraph_ne_threeCycleModel_dependencyGraph` verifies that its dependency graph consists of three isolated self-loops rather than the directed 3-cycle $1 \to 2 \to 3 \to 1$ of Figure 7(b).

## Source & Attribution

- **Title**: *Asymptotic behavior for a general class of spreading models*
- **Author(s)**: K. M. D. Chan, D. T. Crommelin, M. R. H. Mandjes
- **Copyright**: Copyright © 2025 K. M. D. Chan, D. T. Crommelin, M. R. H. Mandjes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02437 (`arXiv:2511.02437v1`); arXiv q-bio.PE (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
