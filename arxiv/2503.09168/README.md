# Optimal Control for Multiagent Systems with Simultaneous Aggregation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of:

- **Authors**: Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda
- **Title**: *"Optimal control for multiagent systems with simultaneous aggregation"*
- **Source**: `arXiv:2503.09168v1` (2025), https://arxiv.org/abs/2503.09168

All definitions, examples, lemmas, propositions, amended theorems, and counterexamples are formalized inside `namespace Papers.arxiv_2503_09168` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two source-statement discrepancies in Theorem 3.6 and Theorem 4.3 are documented with counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Mathematical Overview

The paper studies an optimal control problem for multiagent systems in the Wasserstein space $\mathscr{P}_2(\mathbb{R}^d)$ using a lifted formulation on the space of probability measures $\mathscr{P}(\Gamma_I)$ over continuous agent trajectories $\Gamma_I = C^0(I; \mathbb{R}^d)$ on a compact time interval $I = [a, b]$. A time-localized multiplicity
$$\mathrm{Mul}_{\boldsymbol{\eta}}(t, y) := \boldsymbol{\eta}(\mathsf{e}_t^{-1}(\{y\})) = ({\mathsf{e}_t}_\sharp \boldsymbol{\eta})(\{y\}) \in [0, 1]$$
is introduced to favor simultaneous spatial aggregation of particles at the same instant $t$, leading to horizon-dependent meeting times and sticky-particle behavior (Example 2.4).

The formalization establishes:
1. Measure-theoretic Fatou-type lower semicontinuity inequalities for sequences of Borel integrands against narrowly converging probability measures (Lemma 3.1 and Corollary 3.2), and sequential lower semicontinuity of compositions with upper semicontinuous set-valued maps via the Portmanteau theorem (Proposition 3.3).
2. Sequential lower semicontinuity of nonlocal integral functionals with multiplicity on $\Gamma_I \times L^q(I; \mathbb{R}^d) \times \mathscr{P}(\Gamma_I)$ and on $\mathscr{P}(W^{1,q}(I; \mathbb{R}^d))$ for $1 \le q \le \infty$ (Theorem 3.4(i)–(ii)), sequential lower semicontinuity of the total multiagent cost functional $\mathscr{E}_{\psi,\phi} = \mathscr{L}_\psi + \mathscr{G}_\phi$ (Proposition 3.5), a counterexample to literal Theorem 3.6 without velocity bounds, and sharp existence of optimal multiagent plans in $\boldsymbol{S}_{[0,T]}(\mu)$ under uniform $L^q$-derivative bounds or linear velocity growth (Theorem 3.6).
3. Behavior of multiplicity and cost functionals under time-interval restriction and disintegration-based measure concatenation (Definition 4.1 and Proposition 4.2), a counterexample to literal Theorem 4.3 without closedness of trajectory solution graphs on subintervals, and the repaired Dynamic Programming Principle for $V_T(\tau, \mu)$ together with monotonicity and constancy characterization of the step cost $\ell_{\boldsymbol{\eta}}(s)$ (Theorem 4.3).

## Module Map

- `Papers/arxiv_2503_09168.lean`: Top-level umbrella module exporting all modules below.
- `Papers/arxiv_2503_09168/Defs.lean`: Section 2 preliminaries ($\Gamma_I$, $\mathsf{e}_t$, $\dot{\mathsf{e}}_t$, `measurable_derivEval`), Definition 2.1 (`trajectorySolutions`, `liftedSolutions`, `HasClosedSolutionGraph`, `continuous_evalPushforward_wasserstein_of_hasFiniteMoment`, `hasClosedSolutionGraph_closedBall_of_continuous`, `hasClosedSolutionGraph_linearGrowth_closedBall`, `hasClosedSolutionGraph_cmr_closedBall`), Definition 2.2 (`multiplicityENNReal`, `multiplicity`), and Definition 2.3 (`IsAdmissibleFinalCost`, `IsAdmissibleRunningCost`, `IsAdmissibleWeight`, `runningCost`, `finalCost`, `totalCost`, `IsOptimalMultiagentPlan`).
- `Papers/arxiv_2503_09168/Example.lean`: Section 2, Example 2.4 (`examplePointP`, `examplePointQ`, `exampleNoSolution_of_lt`, `example_infeasible_of_lt`, `exampleAlphaBar`, `exampleSBar`, `exampleAlphaBar_eq_zero_of_ge`, `exampleAlphaBar_isLeast_feasible`, `exampleTraj`, `examplePath`, `lipschitzWith_examplePath`, `examplePlan`, `examplePlan_isOptimalMultiagentPlan`).
- `Papers/arxiv_2503_09168/Semicontinuity.lean`: Section 3 (Part 1), Lemma 3.1 (`lowerEnvelopeSeq`, `liminfEnvelope`, `lemma_semicont`), Corollary 3.2 (`cor_lscabs`, `cor_lscabs_nnreal`), and Proposition 3.3 (`IsUpperSemicontinuousSetValued`, `compositeInnerMap`, `prop_lscinner`, `prop_lscinner_Icc`, `isSeqLowerSemicontinuous_multiplicity_comp`, `isSeqLowerSemicontinuous_multiplicity_comp_fst`).
- `Papers/arxiv_2503_09168/ButtazzoLSC.lean`: Section 3 (Part 2a), Theorem 3.4(i) (`buttazzoFunctional`, `buttazzoCompositeIntegrand`, `continuous_evalPushforward_time`, `measurable_multiplicity_joint`, `thm_butlsc_i`).
- `Papers/arxiv_2503_09168/SobolevPaths.lean`: Section 3 (Part 2b), Sobolev path space $W^{1,q}(I; \mathbb{R}^d)$, bi-Lipschitz equivalence and canonical $W^{1,q}$ homeomorphism (`SobolevPathSpace`, `sobolevW1qDist_biLipschitz`, `SobolevPathSpace.w1qUniformEquiv`, `SobolevPathSpace.w1qHomeomorph`), Theorem 3.4(ii) (`liftedButtazzoFunctional`, `thm_butlsc_ii`), and Proposition 3.5 (`isSeqLowerSemicontinuous_finalCost`, `isSeqLowerSemicontinuous_runningCost_sobolev`, `prop_lsc`).
- `Papers/arxiv_2503_09168/WeakSelector.lean`: Section 3 (Part 2b), weak-$L^q$ closed-graph selector and lower bound (`ae_Ioo_restrict_Icc`, `continuous_uncurry_extendCurve`, `runningCost_subseq_liminf_le`).
- `Papers/arxiv_2503_09168/Existence.lean`: Section 3 (Part 2b), amended Theorem 3.6 (`thm_existence_minimizers`, `thm_existence_minimizers_of_growth`, `nonvacuous_thm_existence_minimizers`).
- `Papers/arxiv_2503_09168/Concatenation.lean`: Section 4, Definition 4.1 (`restrictCurve`, `concatCurve`, `restrictMeasure`, `evalDisintegrationKernel`, `concatCouplingMeasure`, `concatMeasure`), Proposition 4.2 (`multiplicity_restrictMeasure`, `runningCost_concatMeasure`, `finalCost_concatMeasure`, `runningCost_restrictMeasure_le`, `finalCost_restrictMeasure_right`), second-moment preservation (`hasFiniteMoment_restrictMeasure`, `hasFiniteMoment_concatMeasure`), and restriction/concatenation of lifted solutions (`concatMeasure_mem_liftedSolutions`).
- `Papers/arxiv_2503_09168/DynamicProgramming.lean`: Section 4, amended Theorem 4.3 (`HasClosedSolutionGraphOnSubintervals`, `HasFiniteMomentSolutionsOnSubintervals`, `hasClosedSolutionGraphOnSubintervals_linearGrowth_closedBall`, `hasClosedSolutionGraphOnSubintervals_cmr_closedBall`, `valueFunction`, `dppStepCost`, `thm_dpp`, `dppStepCost_monotone`, `dppStepCost_const_iff_eq_totalCost`, `thm_dpp_const_closedBall`, `nonvacuous_thm_dpp`).
- `Papers/arxiv_2503_09168/ExistenceCounterexample.lean`: Counterexample for literal Theorem 3.6 without velocity bounds (`counterexample_thm_existence_minimizers`).
- `Papers/arxiv_2503_09168/DPPCounterexample.lean`: Counterexample for literal Theorem 4.3 without `HasClosedSolutionGraphOnSubintervals` (`counterexample_thm_dpp_without_closed_graph`).
- `## Formalization Notes`: Detailed formalization notes for `arXiv:2503.09168v1` with counterexamples and adjusted formulations.

## Fidelity Table

| Source Item | Kind | Lean Declaration | Module | Carrier / Representation | Proof Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2 ($\Gamma_I$, $\mathsf{e}_t$, $\dot{\mathsf{e}}_t$) | Definition | `PathSpace`, `evalMap`, `derivEval`, `measurable_evalMap`, `measurable_derivEval` | `Defs.lean` | `C(Set.Icc a b, EuclideanSpace ℝ (Fin d))` | Proved (standard Lean axioms) | Uniform norm topology, Borel $\sigma$-algebra, Borel measurability of $\dot{\mathsf{e}}_t$ |
| Definition 2.1 | Definition | `trajectorySolutions`, `liftedSolutions`, `HasClosedSolutionGraph`, `hasClosedSolutionGraph_linearGrowth_closedBall` | `Defs.lean` | `AbsolutelyContinuousOnInterval`, `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`, `ProbabilityMeasure (PathSpace a b d)` | Proved (standard Lean axioms) | Support inclusion on `(e_a, id)_# η`, $W_2$-continuous curves $\boldsymbol{\theta}$, and a.e. characterization for $\boldsymbol{\eta} \in \mathscr{P}_2(\Gamma_I)$ |
| Definition 2.2 | Definition | `multiplicityENNReal`, `multiplicity`, `multiplicityENNReal_eq_preimage`, `multiplicityENNReal_eq_setOf` | `Defs.lean` | `ProbabilityMeasure (PathSpace a b d) → ℝ` | Proved (standard Lean axioms) | All three equivalent formulations and bounds in $[0, 1]$ |
| Definition 2.3 | Definition | `IsAdmissibleFinalCost`, `IsAdmissibleRunningCost`, `IsAdmissibleWeight`, `runningCost`, `finalCost`, `totalCost`, `IsOptimalMultiagentPlan` | `Defs.lean` | `ProbabilityMeasure (PathSpace a b d) → ℝ≥0∞` | Proved (standard Lean axioms) | Running, final, and total cost functionals and problem $(P)$ |
| Example 2.4 | Example | `exampleNoSolution_of_lt`, `example_infeasible_of_lt`, `exampleAlphaBar_isLeast_feasible`, `exampleAlphaBar_eq_zero_of_ge`, `examplePath`, `examplePlan_isOptimalMultiagentPlan` | `Example.lean` | `PathSpace 0 T 2`, `EuclideanSpace ℝ (Fin 2)` | Proved / GENERALIZES (standard Lean axioms) | Infeasibility for $T < \sqrt{1+R^2}$ holds without $R > 0$; optimality of $1$-Lipschitz sticky trajectories for $T \ge \sqrt{1+R^2}$ |
| Lemma 3.1 | Lemma | `lowerEnvelopeSeq`, `liminfEnvelope`, `lemma_semicont` | `Semicontinuity.lean` | `ProbabilityMeasure X`, `[MetricSpace X]` | GENERALIZES (standard Lean axioms) | Omits `SeparableSpace X` hypothesis via increasing l.s.c. envelopes and Portmanteau |
| Corollary 3.2 | Corollary | `cor_lscabs`, `cor_lscabs_nnreal` | `Semicontinuity.lean` | `ProbabilityMeasure X × Λ` | GENERALIZES (standard Lean axioms) | Omits `SeparableSpace` on `X`, `Λ` and derives slice measurability from `IsSeqLowerSemicontinuous` |
| Proposition 3.3 | Proposition | `IsUpperSemicontinuousSetValued`, `compositeInnerMap`, `prop_lscinner`, `prop_lscinner_Icc` | `Semicontinuity.lean` | `ProbabilityMeasure W`, `C(W, Y)` | GENERALIZES (standard Lean axioms) | Omits `SeparableSpace` on `X, Y, W`; includes literal $[0, 1]$ variant `prop_lscinner_Icc` |
| Theorem 3.4(i) | Theorem | `buttazzoFunctional`, `buttazzoCompositeIntegrand`, `thm_butlsc_i` | `ButtazzoLSC.lean` | `PathSpace a b d × Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)) × ProbabilityMeasure (PathSpace a b d)` | GENERALIZES (standard Lean axioms) | Strong $\Gamma_I$, weak $L^q(I; \mathbb{R}^d)$ (`WeakSpace`), narrow $\mathscr{P}(\Gamma_I)$ topologies for all $1 \le q \le \infty$ |
| Theorem 3.4(ii) | Theorem | `SobolevPathSpace`, `SobolevPathSpace.w1qHomeomorph`, `liftedButtazzoFunctional`, `thm_butlsc_ii` | `SobolevPaths.lean` | `ProbabilityMeasure (SobolevPathSpace a b hab d q)` | GENERALIZES (standard Lean axioms) | Sequential narrow l.s.c. on $\mathscr{P}(W^{1,q}(I; \mathbb{R}^d))$ (with canonical $W^{1,q}$ equivalence) for all $1 \le q \le \infty$ |
| Proposition 3.5 | Proposition | `isSeqLowerSemicontinuous_finalCost`, `isSeqLowerSemicontinuous_runningCost_sobolev`, `prop_lsc` | `SobolevPaths.lean` | `ProbabilityMeasure (SobolevPathSpace a b hab d q)` | GENERALIZES (standard Lean axioms) | Sequential narrow l.s.c. of $\mathscr{L}_\psi$, $\mathscr{G}_\phi$, and $\mathscr{E}_{\psi,\phi}$ for all $1 \le q \le \infty$ |
| Theorem 3.6 (Existence of minimizers) | Theorem | `thm_existence_minimizers`, `thm_existence_minimizers_of_growth`, `nonvacuous_thm_existence_minimizers`, `counterexample_thm_existence_minimizers` | `WeakSelector.lean`, `Existence.lean`, `ExistenceCounterexample.lean` | `ProbabilityMeasure (PathSpace 0 T d)`, `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))` | Disproved literal / Proved sharp repair (standard Lean axioms) | Counterexample to literal Def 2.1 statement in `ExistenceCounterexample.lean`; adjusted formulations under uniform $L^q$-derivative bound ($1 < q < \infty$) or linear velocity growth ($q = 2$) |
| Definition 4.1 | Definition | `restrictCurve`, `concatCurve`, `restrictMeasure`, `evalDisintegrationKernel`, `concatMeasure` | `Concatenation.lean` | `PathSpace a c d`, `ProbabilityMeasure (PathSpace a c d)`, `ProbabilityTheory.condDistrib` | Proved (standard Lean axioms) | Curve/measure restriction and disintegration-based measure concatenation |
| Proposition 4.2 | Proposition | `multiplicity_restrictMeasure`, `runningCost_concatMeasure`, `finalCost_concatMeasure`, `runningCost_restrictMeasure_le`, `finalCost_restrictMeasure_right` | `Concatenation.lean` | `ProbabilityMeasure (PathSpace a c d)` | Proved (standard Lean axioms) | All 4 items of Proposition 4.2 |
| Theorem 4.3 | Theorem | `HasClosedSolutionGraphOnSubintervals`, `HasFiniteMomentSolutionsOnSubintervals`, `valueFunction`, `dppStepCost`, `thm_dpp`, `dppStepCost_monotone`, `dppStepCost_const_iff_eq_totalCost`, `counterexample_thm_dpp_without_closed_graph` | `DynamicProgramming.lean`, `DPPCounterexample.lean` | `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞` | Disproved literal / Proved sharp repair (standard Lean axioms) | Counterexample without subinterval closed graphs in `DPPCounterexample.lean`; adjusted formulation adds `HasClosedSolutionGraphOnSubintervals τ T F` (for continuous $\boldsymbol{\theta}$) and `HasFiniteMomentSolutionsOnSubintervals τ T F` |

## Formalization Notes

- **Paper**: Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda, *"Optimal control for multiagent systems with simultaneous aggregation"*, `arXiv:2503.09168v1` (2025).

Both items below document repairable source-statement discrepancies in the compiled source `main.tex` (`arXiv:2503.09168v1`): for each, we provide a concrete counterexample proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) satisfying all stated assumptions, together with the corresponding sharp repaired theorem(s).

---

### 1. Theorem 3.6 (Existence of minimizers, `main.tex:314–319`)

### Note

Theorem 3.6 (`main.tex:314–316`) asserts that for any $T > 0$ and $\mu \in \mathscr{P}_2(\mathbb{R}^d)$, the functional $\mathscr{E}_{\psi,\phi}$ admits a minimizer in $\boldsymbol{S}_{[0,T]}(\mu)$, arguing (`main.tex:318`) from $W_2$-compactness of $\boldsymbol{S}_{[0,T]}(\mu) \subseteq \mathscr{P}_2(\Gamma_{[0,T]})$ (Definition 2.1, `main.tex:107–117`) and sequential lower semicontinuity of $\mathscr{E}_{\psi,\phi}$ on $\mathscr{P}(W^{1,q}([0,T]; \mathbb{R}^d))$ for $q \in [1, +\infty)$ (Proposition 3.5, `main.tex:305–311`).

However, $W_2$-compactness of $\boldsymbol{S}_{[0,T]}(\mu)$ in $\mathscr{P}_2(C^0([0,T]; \mathbb{R}^d))$ (together with admissibility of $F, G, L, \psi, \phi$ and closedness of the trajectory solution graph) does not guarantee a uniform $L^q$-bound on trajectory derivatives (nor uniform tightness / compactness in $W^{1,q}([0,T]; \mathbb{R}^d)$). Consequently, a minimizing sequence in $\boldsymbol{S}_{[0,T]}(\mu)$ may converge in $W_2(\Gamma_{[0,T]})$ while exhibiting high-frequency velocity oscillations whose running cost drops strictly in the limit.

### Counterexample (`Papers.arxiv_2503_09168.counterexample_thm_existence_minimizers`)

In `Papers/arxiv_2503_09168/ExistenceCounterexample.lean`, we construct admissible data on $[0, 1]$ in $\mathbb{R}^3$ (`coneF`, `coneL`, $\psi = \phi \equiv 1$, $G \equiv 0$, $\mu = \delta_0$) built from the curves $\gamma_n(t) = (t, \frac{t}{n}\cos(n^3 t), \frac{t}{n}\sin(n^3 t))$ (`coneCurve n`, for $n \ge 1$) and $\gamma_\infty(t) = (t, 0, 0)$ (`coneLimit`):
- `coneF` satisfies `HasClosedSolutionGraph 0 1 zero_le_one coneF`;
- $\boldsymbol{S}_{[0,1]}(\delta_0)$ is nonempty;
- for *every* $\mu' \in \mathscr{P}_2(\mathbb{R}^3)$, every $\boldsymbol{\eta} \in \boldsymbol{S}_{[0,1]}(\mu')$ has finite second moment and $\boldsymbol{S}_{[0,1]}(\mu')$ is $W_2$-compact in $\mathscr{P}_2(\Gamma_{[0,1]})$;
- with running Lagrangian $L(t, x, z, \nu) = \max(0, 1 - (x_1 z_2 - x_2 z_1))$ in 0-indexed coordinates $x = (x_0, x_1, x_2), z = (z_0, z_1, z_2) \in \mathbb{R}^3$ (`coneL`), $\inf_{\boldsymbol{\eta} \in \boldsymbol{S}_{[0,1]}(\delta_0)} \mathscr{E}_{\psi,\phi}(\boldsymbol{\eta}) = 0$ (witnessed by $\delta_{\gamma_{n+1}}$), yet every $\boldsymbol{\eta} \in \boldsymbol{S}_{[0,1]}(\delta_0)$ has strictly positive cost, so no optimal multiagent plan exists.

### Adjusted formulations (`Papers/arxiv_2503_09168/Existence.lean`)

- `Papers.arxiv_2503_09168.thm_existence_minimizers`: restores Theorem 3.6 under the sharp additional hypotheses $1 < q < \infty$ and a uniform $L^q$-derivative bound
  $$\exists C \in \mathbb{R},\ \forall \boldsymbol{\eta} \in \boldsymbol{S}_{[0,T]}(\mu),\ \int_{\Gamma_{[0,T]}} \int_0^T \|\dot{\gamma}(t)\|^q \,\mathrm{d}t\,\mathrm{d}\boldsymbol{\eta}(\gamma) \le C.$$
- `Papers.arxiv_2503_09168.thm_existence_minimizers_of_growth`: derives the $q = 2$ existence theorem via Gronwall's inequality under the linear velocity-growth condition $\|v\| \le C_g \big(1 + \|x\| + (\int \|y\|^2\,\mathrm{d}\theta)^{1/2}\big)$ for $v \in F(t, x, \theta)$ (as in Definition 2.1 / `[CMR]`), verified joint-nonvacuous by `Papers.arxiv_2503_09168.nonvacuous_thm_existence_minimizers`.

---

### 2. Theorem 4.3 (Dynamic Programming Principle, `main.tex:355–386`)

### Note

Theorem 4.3 (`main.tex:355–361`) states that for $0 \le \tau \le s \le T$ and $\mu \in \mathscr{P}_2(\mathbb{R}^d)$,
$$V_T(\tau, \mu) = \inf_{\boldsymbol{\eta} \in \boldsymbol{S}_{[\tau, T]}(\mu)} \ell_{\boldsymbol{\eta}}(s), \qquad \ell_{\boldsymbol{\eta}}(s) := \mathscr{L}_\psi(\boldsymbol{\eta}|_{[\tau,s]}) + V_T(s, {\mathsf{e}_s}_\sharp \boldsymbol{\eta}),$$
and that $s \mapsto \ell_{\boldsymbol{\eta}}(s)$ is nondecreasing on $[\tau, T]$ and constant if and only if $V_T(\tau, \mu) = \mathscr{E}_{\psi,\phi}(\boldsymbol{\eta})$. The proof (`main.tex:368–371, 378`) invokes $\boldsymbol{\eta}^\varepsilon|_{[s,T]} \in \boldsymbol{S}_{[s,T]}({\mathsf{e}_s}_\sharp \boldsymbol{\eta}^\varepsilon)$ and $\boldsymbol{\eta}_1 \oplus \boldsymbol{\eta}_2^\varepsilon \in \boldsymbol{S}_{[\tau,T]}(\mu)$.

Under Definition 2.1 (`main.tex:113`), membership $\boldsymbol{\eta} \in \boldsymbol{S}_I(\mu)$ is defined by the support inclusion $\mathrm{supp}((\mathsf{e}_a, \mathrm{Id})_\sharp \boldsymbol{\eta}) \subseteq \mathrm{graph}(S^{\{{\mathsf{e}_t}_\sharp \boldsymbol{\eta}\}}_I)$. Because the support of a pushforward measure is closed, restricting $\boldsymbol{\eta}$ to a subinterval $[a', b'] \subseteq [\tau, T]$ can introduce new accumulation points in $\mathrm{supp}((\mathsf{e}_{a'}, \mathrm{Id})_\sharp (\boldsymbol{\eta}|_{[a',b']}))$ that fail to lie in $\mathrm{graph}(S^{\cdot}_{[a',b']})$ unless the trajectory solution graph is closed on subintervals (and likewise closedness on $[\tau, T]$ is required to pass from a.e. membership of concatenated paths to support inclusion).

### Counterexample (`Papers.arxiv_2503_09168.counterexample_thm_dpp_without_closed_graph`)

In `Papers/arxiv_2503_09168/DPPCounterexample.lean`, we construct admissible data on $[0, 2]$ in $\mathbb{R}^2$ (`dppExampleF`, $\psi = \phi \equiv 1$, $L \equiv 0$, $G \equiv 0$, $\mu = \delta_0$) together with the discrete plan $\boldsymbol{\eta}^* = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{\gamma_{n+1}}$ (`dppPlan`), where $\gamma_n(t) = (\max(0, 1 - |2nt - 1|), \min(t, 1)/n)$ (`dppCurve n`):
- `dppExampleF` satisfies `HasClosedSolutionGraph 0 2 zero_le_two dppExampleF` on the full interval $[0, 2]$;
- for every subinterval $[a', b'] \subseteq [0, 2]$ and every $\mu' \in \mathscr{P}_2(\mathbb{R}^2)$, $\boldsymbol{S}_{[a',b']}(\mu')$ has finite second moments and is $W_2$-compact;
- $\boldsymbol{\eta}^* \in \boldsymbol{S}_{[0,2]}(\delta_0)$ has total cost $0 = V_2(0, \delta_0)$;
- yet on $[1, 2]$, $\gamma_n|_{[1,2]} \to 0$ uniformly while $0 \notin \mathrm{graph}(S^{\cdot}_{[1,2]})$, forcing $\boldsymbol{S}_{[1,2]}({\mathsf{e}_1}_\sharp \boldsymbol{\eta}') = \emptyset$ for every $\boldsymbol{\eta}' \in \boldsymbol{S}_{[0,2]}(\delta_0)$. Thus at $s = 1$, all three assertions of Theorem 4.3 fail:
  1. $V_2(0, \delta_0) = 0 \ne \top = \inf_{\boldsymbol{\eta}' \in \boldsymbol{S}_{[0,2]}(\delta_0)} \ell_{\boldsymbol{\eta}'}(1)$;
  2. $\ell_{\boldsymbol{\eta}^*}(1) = \top \not\le 0 = \ell_{\boldsymbol{\eta}^*}(2)$;
  3. $V_2(0, \delta_0) = \mathscr{E}_{\psi,\phi}(\boldsymbol{\eta}^*)$ even though $s \mapsto \ell_{\boldsymbol{\eta}^*}(s)$ is not constant on $[0, 2]$.

### Adjusted formulation (`Papers/arxiv_2503_09168/DynamicProgramming.lean`)

- `Papers.arxiv_2503_09168.thm_dpp`, `Papers.arxiv_2503_09168.dppStepCost_monotone`, and `Papers.arxiv_2503_09168.dppStepCost_const_iff_eq_totalCost` add `HasClosedSolutionGraphOnSubintervals τ T F` (closedness of the trajectory solution graph on every compact subinterval $[a', b'] \subseteq [\tau, T]$ across all continuous curves $\boldsymbol{\theta} \in C^0([a', b']; \mathscr{P}_2(\mathbb{R}^d))$, which are $W_2$-bounded on $[a', b']$ and include all marginal curves $t \mapsto {\mathsf{e}_t}_\sharp \boldsymbol{\eta}$ of plans $\boldsymbol{\eta} \in \mathscr{P}_2(\Gamma_{[a', b']})$ via `continuous_evalPushforward_wasserstein_of_hasFiniteMoment` as well as canonical linear-growth and CMR dynamics via `hasClosedSolutionGraphOnSubintervals_linearGrowth_closedBall` and `hasClosedSolutionGraphOnSubintervals_cmr_closedBall`) together with the standing Definition 2.1 assumption `HasFiniteMomentSolutionsOnSubintervals τ T F` (`main.tex:116`, $\boldsymbol{S}_{[a', b']}(\mu') \subseteq \mathscr{P}_2(\Gamma_{[a', b']})$), with constant closed-ball specialization `thm_dpp_const_closedBall` and joint non-vacuity witness `nonvacuous_thm_dpp`.

## Source & Attribution

- **Title**: Optimal control for multiagent systems with simultaneous aggregation
- **Authors / Creators**: Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda
- **Copyright Notice**: Copyright © 2025 Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda
- **Source Identifier & URI**: `arXiv:2503.09168v1`, https://arxiv.org/abs/2503.09168
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as is", without warranty of any kind, express or implied, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation & Modification Notice**: This directory and `Papers/arxiv_2503_09168.lean` constitute an AI-generated adaptation of the source paper (`arXiv:2503.09168v1`), translating and formalizing its mathematical definitions, examples, lemmas, propositions, theorems, corollaries, and proofs into Lean 4 source code and accompanying documentation.
- **Non-Endorsement Notice**: Nothing in this adaptation constitutes or may be construed as permission to assert or imply that the original authors or attribution parties are connected with, sponsor, endorse, or grant official status to this Lean 4 formalization.
