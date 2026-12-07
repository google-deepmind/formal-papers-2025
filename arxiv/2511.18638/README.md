# Forward-Backward-Forward Dynamical System for Solving Mixed Variational Inequality Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chidi Elijah Nwakpa, Chinedu Izuchukwu, and Chibueze Christian Okeke,
*Forward-Backward-Forward Dynamical System for Solving Mixed Variational Inequality Problems*
(`arXiv:2511.18638v1`, `Dynamical_system_for_MVIP.tex`).

## Module Structure

- [`Defs.lean`](Papers/arxiv_2511_18638/Defs.lean): Mixed variational inequality solution set `mviSolutionSet` and special
  cases (`mviSolutionSet_charIndicator_eq_vip`, `mviSolutionSet_zero_eq_argmin`); generalized
  monotonicity hierarchy (`IsMonotoneOnSet`, `IsStronglyMonotoneOnSet`, `IsPseudomonotoneOnSet`,
  `IsHPseudomonotoneOnSet`, `IsHStronglyPseudomonotoneOnSet`,
  `le_of_isStronglyMonotoneOnSet_of_isLipschitzOnSet`, `isHPseudomonotoneOnSet_charIndicator_iff`);
  standing assumptions (`HasGeneralMonotonicityOn`, `IsSeqWeaklyContinuousOn`,
  `HasMVILyapunovAssumptions`, `HasMVIConvergenceAssumptions`); equilibrium stability notions
  (`IsEquilibriumPoint`, `IsStableEquilibrium`, `IsAsymptoticallyStableEquilibrium`,
  `IsExponentiallyStableEquilibrium`, `IsGloballyExponentiallyStable`); the continuous-time
  forward-backward-forward (FBF) auxiliary map `fbfAuxMap` and vector field `fbfVectorField`;
  strong global solutions `IsStrongGlobalFBFSol`; and explicit Tseng discretization
  `tsengFBFIterate`.
- [`Preliminaries.lean`](Papers/arxiv_2511_18638/Preliminaries.lean): Proximal operator variational inequality
  (`inner_sub_proximalOp_le`, Lemma 2.7), Lipschitz continuity of `fbfAuxMap` and `fbfVectorField`
  (`lipschitzWith_fbfAuxMap`, `lipschitzWith_fbfVectorField`, Lemma 2.11), global flow existence and
  uniqueness (`fbfFlow`, `isStrongGlobalFBFSol_of_isAutonomousFlowSol`, `eq_fbfFlow_of_isAutonomousFlowSol`),
  equilibrium-solution characterization (`mem_mviSolutionSet_iff_fbfVectorField_eq_zero`),
  continuous quasi-Fejér / $L^p$ decay (`tendsto_zero_of_quasiFejer_lp`, Lemma 2.8), continuous
  Opial weak convergence (`tendsto_toWeakSpace_of_opial`, Lemma 2.9), Gronwall exponential
  inequality (`le_mul_exp_add_div_of_ae_deriv_le`, Lemma 2.10), and local absolute continuity
  estimates (`locallyAC_fbfAuxMap`, `locallyAC_norm_sq`).
- [`Convergence.lean`](Papers/arxiv_2511_18638/Convergence.lean): Lyapunov dissipation inequality
  (`inner_fbfVectorField_sub_le`, `inner_deriv_sub_le_of_hasDerivAt`, `ae_inner_deriv_sub_le`,
  Lemma 3.4), monotonicity of $\|x(t) - \bar{x}\|^2$, boundedness of trajectories, $L^2$-integrability
  of $\|x(t) - y(x(t))\|^2$, and asymptotic vanishing $\|x(t) - y(x(t))\| \to 0$
  (`antitoneOn_norm_sub_sq`, `norm_sub_le_initial`, `exists_tendsto_norm_sub`,
  `integrableOn_norm_sub_fbfAuxMap_sq`, `tendsto_norm_sub_fbfAuxMap_zero`, Lemma 3.5), and weak
  convergence of trajectories to a solution of MVI (`weakClusterPoint_mem_mviSolutionSet`,
  `exists_mem_mviSolutionSet_tendsto_toWeakSpace`, Theorem 3.6).
- [`Stability.lean`](Papers/arxiv_2511_18638/Stability.lean): Existence and uniqueness of the MVI solution under
  $h$-strong pseudomonotonicity (`mviSolutionSet_subsingleton_of_hStronglyPseudomonotone`,
  `exists_mem_mviSolutionSet_of_hStronglyPseudomonotone`,
  `existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone`), key residual lower bound
  (`norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone`), exponential squared-norm decay
  (`norm_sub_sq_le_exp_of_hStronglyPseudomonotone`), and global exponential stability of the
  unique equilibrium point (`isGloballyExponentiallyStable_fbfVectorField`,
  `existsUnique_isGloballyExponentiallyStable_fbfVectorField`, Theorem 3.7).
- [`Examples.lean`](Papers/arxiv_2511_18638/Examples.lean): Worked examples from Section 4 (`ex1Op`/`ex1Potential` for
  Example 4.1, `ex2Op` for Example 4.2, and `ex3Loss` for Example 4.3) plus joint intended-domain
  non-vacuity witnesses (`jointWitness_hasMVIConvergenceAssumptions`,
  `jointWitness_globallyExponentiallyStable`).

## Source Correspondence

| Paper item (`Dynamical_system_for_MVIP.tex`) | Lean declaration(s) |
|:--- |:--- |
| Problem (1.1) (MVI) & special cases (1.2) (VIP), minimization | `mviSolutionSet`, `mviSolutionSet_charIndicator_eq_vip`, `mviSolutionSet_zero_eq_argmin` |
| Definition 2.3 (Stability notions) | `IsEquilibriumPoint`, `IsStableEquilibrium`, `IsAsymptoticallyStableEquilibrium`, `IsExponentiallyStableEquilibrium`, `IsGloballyExponentiallyStable` |
| Definition 2.5 (Lipschitz & generalized monotonicity) | `IsLipschitzOnSet`, `IsMonotoneOnSet`, `IsStronglyMonotoneOnSet`, `IsPseudomonotoneOnSet`, `IsHPseudomonotoneOnSet`, `IsHStronglyPseudomonotoneOnSet` |
| Remark 2.6(1)–(2) | `le_of_isStronglyMonotoneOnSet_of_isLipschitzOnSet`, `isHPseudomonotoneOnSet_charIndicator_iff`, `IsMonotoneOnSet.isHPseudomonotoneOnSet`, `IsHStronglyPseudomonotoneOnSet.isHPseudomonotoneOnSet` |
| Lemma 2.7 (Proximal inequality) | `inner_sub_proximalOp_le` |
| Lemma 2.8 (Quasi-Fejér / $L^p$ decay) | `tendsto_zero_of_quasiFejer_lp` |
| Lemma 2.9 (Continuous Opial lemma) | `tendsto_toWeakSpace_of_opial` |
| Lemma 2.10 (Gronwall inequality) | `le_mul_exp_add_div_of_ae_deriv_le` |
| Lemma 2.11 (Lipschitz auxiliary map) | `lipschitzWith_fbfAuxMap`, `lipschitzWith_fbfVectorField` |
| Dynamical system (3.2) & Remark 3.3 | `fbfAuxMap`, `fbfVectorField`, `IsStrongGlobalFBFSol`, `fbfFlow`, `isStrongGlobalFBFSol_of_isAutonomousFlowSol`, `eq_fbfFlow_of_isAutonomousFlowSol`, `mem_mviSolutionSet_iff_fbfVectorField_eq_zero` |
| Lemma 3.4 (Lyapunov inequality) | `inner_fbfVectorField_sub_le`, `inner_deriv_sub_le_of_hasDerivAt`, `ae_inner_deriv_sub_le` |
| Lemma 3.5 (Boundedness & $L^2$ residual decay) | `antitoneOn_norm_sub_sq`, `norm_sub_le_initial`, `exists_tendsto_norm_sub`, `integrableOn_norm_sub_fbfAuxMap_sq`, `tendsto_norm_sub_fbfAuxMap_zero` |
| Theorem 3.6 (Weak convergence) | `weakClusterPoint_mem_mviSolutionSet`, `exists_mem_mviSolutionSet_tendsto_toWeakSpace` |
| Theorem 3.7 (Global exponential stability) | `mviSolutionSet_subsingleton_of_hStronglyPseudomonotone`, `exists_mem_mviSolutionSet_of_hStronglyPseudomonotone`, `existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone`, `norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone`, `norm_sub_sq_le_exp_of_hStronglyPseudomonotone`, `isGloballyExponentiallyStable_fbfVectorField`, `existsUnique_isGloballyExponentiallyStable_fbfVectorField` |
| Example 4.1 | `ex1Set`, `ex1Potential`, `ex1Op`, `ex1_isHPseudomonotoneOnSet`, `ex1_not_isPseudomonotoneOnSet`, `ex1_mviSolutionSet_eq`, `ex1_hasMVILyapunovAssumptions` |
| Example 4.2 | `ex2Set`, `ex2Op`, `ex2Op_isHStronglyPseudomonotone`, `ex2Op_not_monotone`, `ex2Op_lipschitzWith` |
| Example 4.3 | `logisticLoss`, `l1Reg`, `ex3Loss`, `convexOn_logisticLoss`, `convexOn_l1Reg`, `convexOn_ex3Loss` |

See `## Formalization Notes` for minor mathematical edge-case clarifications encountered during formalization.

## Formalization Notes

Minor edge-case clarifications identified while formalizing Nwakpa, Izuchukwu, and Okeke,
*Forward-Backward-Forward Dynamical System for Solving Mixed Variational Inequality Problems*
(`arXiv:2511.18638v1`, `Dynamical_system_for_MVIP.tex`):

1. **Remark 2.6(1) — Nontriviality of $\mathcal{C}$ for $\alpha \le \beta$**:
   - **Source statement**: If $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is $\alpha$-strongly monotone and
     $\beta$-Lipschitz continuous on $\mathcal{C}$, then $\alpha \le \beta$.
   - **Clarification**: If $\mathcal{C}$ is empty or a singleton $\{u_0\}$, the strong monotonicity
     and Lipschitz conditions hold vacuously for arbitrary $\alpha > \beta > 0$ (for instance,
     $\mathcal{C} = \{0\}$ and $\mathcal{T} = 0$ satisfy $\alpha$-strong monotonicity with
     $\alpha = 2$ and $\beta$-Lipschitz continuity with $\beta = 1$). The inequality $\alpha \le \beta$
     requires $\mathcal{C}$ to contain at least two distinct points.
   - **Formalization**: [`le_of_isStronglyMonotoneOnSet_of_isLipschitzOnSet`](Papers/arxiv_2511_18638/Defs.lean) assumes
     `∃ u ∈ C, ∃ v ∈ C, u ≠ v`, and [`singleton_strongMonotone_gt_lipschitz`](Papers/arxiv_2511_18638/Examples.lean)
     verifies the singleton counterexample $\mathcal{C} = \{0\}$, $\mathcal{T} = 0$, $\alpha = 2$,
     $\beta = 1$.

2. **Lemma 2.11 — Codomain of the auxiliary operator $y$**:
   - **Source statement**: Writes $\mathrm{prox}_{\lambda h} \circ (I_{\mathcal{H}} - \lambda \mathcal{T}) : \mathcal{H} \to \mathbb{R}$
     under the assumption that $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is $\beta$-Lipschitz
     continuous and $h : \mathcal{H} \to \mathbb{R}$ is a proper, convex, lower semicontinuous
     real-valued function.
   - **Clarification**: The codomain $\mathbb{R}$ is a typo for $\mathcal{H}$: the auxiliary
     operator $y(x) = \mathrm{prox}_{\lambda h}(x - \lambda \mathcal{T}x)$ maps $\mathcal{H}$ into
     $\mathrm{dom}\,h \subseteq \mathcal{H}$. Moreover, without Assumption `(C_3)`
     ($\mathrm{dom}\,h \subseteq \mathcal{C}$), $y(x)$ need not lie in $\mathcal{C}$.
   - **Formalization**: [`lipschitzWith_fbfAuxMap`](Papers/arxiv_2511_18638/Preliminaries.lean) types `fbfAuxMap h T lam` as
     `H → H` (for proper, convex, lower semicontinuous $h : \mathcal{H} \to \overline{\mathbb{R}}$
     and $K$-Lipschitz $\mathcal{T}$), [`fbfAuxMap_mem`](Papers/arxiv_2511_18638/Preliminaries.lean) proves
     `fbfAuxMap h T lam x ∈ C` once `dom h ⊆ C` is present in `HasMVILyapunovAssumptions`, and
     [`fbfAuxMap_not_mem_without_dom_subset`](Papers/arxiv_2511_18638/Examples.lean) verifies a counterexample with
     $\mathcal{C} = \{0\}$ and $h \equiv 0$.

3. **Lemma 3.4 — Pointwise vs. almost-everywhere differentiation for strong global solutions**:
   - **Source statement**: States $\frac{d}{dt}\|x(t) - \bar{x}\|^2 = 2\langle \dot{x}(t), x(t) - \bar{x} \rangle \le -2[1 - \lambda(1 + \beta^2)]\|x(t) - y(x(t))\|^2$
     for all $t \in [0, +\infty)$ along any strong global solution $x$ of dynamical system (3.2).
   - **Clarification**: By Remark 3.3, a strong global solution
     $x \in \mathrm{AC}_{\mathrm{loc}}([0, +\infty), \mathcal{H})$ satisfies $\dot{x}(t) = V(x(t))$ for
     almost every $t \in [0, +\infty)$ (and everywhere when $x$ is a classical $C^1$ solution, such
     as the global flow `fbfFlow` of a Lipschitz vector field).
   - **Formalization**: [`inner_fbfVectorField_sub_le`](Papers/arxiv_2511_18638/Convergence.lean) establishes the vector-field
     bound for every $x \in \mathcal{H}$, [`inner_deriv_sub_le_of_hasDerivAt`](Papers/arxiv_2511_18638/Convergence.lean)
     proves the derivative bound at every differentiability point where $\dot{x}(t) = V(x(t))$, and
     [`ae_inner_deriv_sub_le`](Papers/arxiv_2511_18638/Convergence.lean) proves it almost everywhere on $[0, +\infty)$ for
     all strong global solutions.

4. **Theorem 3.7 — Existence and uniqueness of the equilibrium $\bar{c}$**:
   - **Source statement**: States that when $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is
     $h$-strongly pseudomonotone on $\mathcal{C}$ with modulus $\mu > 0$ and $\beta$-Lipschitz
     continuous with $\beta > 0$, $0 < \lambda < \frac{1}{1 + \beta^2}$, and $h$ is proper, lower
     semicontinuous, and convex (on the standing nonempty closed convex set $\mathcal{C}$ with
     $\mathrm{dom}\,h \subseteq \mathcal{C}$), the unique solution $\bar{c}$ of the MVI is a
     globally exponentially stable equilibrium point of dynamical system (3.2).
   - **Clarification**: The paper's proof omits the existence argument and opens directly by fixing
     a solution $\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$. Mathematically, existence (as
     well as uniqueness) follows unconditionally from Theorem 3.7's stated hypotheses: Hahn–Banach
     affine minorization of $h$ combined with $h$-strong pseudomonotonicity yields coercivity, Ky Fan
     minimax (via Brouwer's fixed-point theorem) yields dual MVI solutions on finite convex hulls in
     a bounded closed convex set $B = \mathcal{C} \cap \overline{B}(x_0, R)$, weak compactness of
     $B$ yields a dual MVI solution, and Minty's trick yields $\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$.
   - **Formalization**: [`existsUnique_mem_mviSolutionSet_of_hStronglyPseudomonotone`](Papers/arxiv_2511_18638/Stability.lean)
     proves existence and uniqueness of $\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$ unconditionally,
     [`existsUnique_isGloballyExponentiallyStable_fbfVectorField`](Papers/arxiv_2511_18638/Stability.lean)
     states and proves Theorem 3.7 without an external existence hypothesis, and
     [`isGloballyExponentiallyStable_fbfVectorField`](Papers/arxiv_2511_18638/Stability.lean) provides the
     $\bar{c}$-parameterized global exponential stability statement for any explicit solution $\bar{c}$.

## Source & Attribution

- **Title**: *Forward-Backward-Forward Dynamical System for Solving Mixed Variational Inequality Problems*
- **Author(s)**: Chidi Elijah Nwakpa, Chinedu Izuchukwu, Chibueze Christian Okeke
- **Copyright**: Copyright © 2025 Chidi Elijah Nwakpa, Chinedu Izuchukwu, Chibueze Christian Okeke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18638 (`arXiv:2511.18638v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
