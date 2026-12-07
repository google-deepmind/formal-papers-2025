# Transition Uncertainties in Constrained Markov Decision Models: A Robust Optimization Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Transition Uncertainties in Constrained Markov Decision Models: A Robust Optimization Approach* (compiled manuscript title: *Generalized transition uncertainties in constrained Markov decision processes*)
- **Author(s)**: V Varagapriya
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.12238 (`arXiv:2503.12238v2`); arXiv math.OC (2025-04-14)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers the mathematical definitions, lemmas, propositions, remarks, theorems, and structural model instantiations of `arXiv:2503.12238` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Classical CMDP & Occupancy-Measure LP Reformulation (Section 2)**:
   - History-dependent, Markovian, and stationary randomized policies (`HistoryPolicy`, `MarkovPolicy`, `StationaryPolicy`) on finite state and action spaces, with canonical trajectory probability measures constructed via Ionescu–Tulcea (`ConstrainedMDP.trajMeasure`).
   - Exact equivalence between the infinite-horizon discounted CMDP problem and its finite-dimensional occupation-measure linear program (`ConstrainedMDP.classicalFeasibleValues_eq_equiLPFeasibleValues`, `ConstrainedMDP.classicalOptVal_eq_equiLPOptVal`), together with policy extraction (`StationaryPolicy.ofOccupancy`, `ConstrainedMDP.isClassicalOptimal_ofOccupancy_of_isEquiLPOptimal`).

2. **Generalized Transition Uncertainty Sets & Inner SOCP Reformulations (Section 3.1, Remark 1, Appendix A Lemma 2)**:
   - Polyhedral and second-order cone transition perturbation sets $\mathfrak{U}$ around observed transition probabilities $\bar{p}$ (`TransitionUncertaintySet`), together with the robust CMDP over history-dependent and stationary policies (`robustHDOptVal`, `robustStationaryOptVal`, and `robustHDOptVal_le_robustStationaryOptVal`).
   - **Lemma 1** (`forall_discountedCost_le_iff_forall_innerSOCP_le`, `innerRobustOptVal_eq_innerSOCPOptVal`): under Assumption 1 ($\gamma(s) > 0$ for all $s \in S$), each inner maximization problem over $\mathfrak{U}$ is equivalent to a finite-dimensional second-order cone program (SOCP) in lifted occupation variables $(\mathfrak{w}, \mathfrak{z})$.
   - **Remark 1 & Appendix A Lemma 2** (`TransitionUncertaintySet.minTransitionMatrix`, `TransitionUncertaintySet.vecMul_inv_minTransitionMatrix_pos_of_inv_pos`, `forall_discountedCost_le_iff_forall_altInnerSOCP_le`, `innerRobustOptVal_eq_altInnerSOCPOptVal`): under the weaker Assumption 2 ($\gamma^T (I - \alpha P_{\min})^{-1} > 0$, implied in particular when $\gamma^T (I - \alpha P_f)^{-1} > 0$ for all $f$ and $P_{\min}$ is irreducible), the lower bound $\mathfrak{w}^T \ge (1 - \alpha)\gamma^T (I - \alpha P_{\min})^{-1}$ yields an alternative equivalent inner SOCP.

3. **Bilinear–SOCP Reformulations via Strong Conic Duality (Section 3.2, Appendix A Theorem 2, Appendix B)**:
   - Explicit Lagrangian derivation (`innerSOCPLagrangian`, `innerSOCPLagrangian_eq_expanded`) and multi-block conic dual correspondence (`innerMixedSOCPProgram`, `isDualFeasible_toMixedSOCPDualVars_iff`).
   - **Theorem 1** (`robustStationaryFeasibleValues_eq_bilinearSOCPFeasibleValues`, `robustStationaryOptVal_eq_bilinearSOCPOptVal`): under Assumption 1 ($\gamma > 0$) and Assumption 3 (strict second-order cone feasibility `TransitionUncertaintySet.IsStrictlySOCFeasible`), the stationary robust CMDP is equivalent to a finite-dimensional bilinear–SOCP problem.
   - **Appendix A Theorem 2** (`robustStationaryFeasibleValues_eq_altBilinearSOCPFeasibleValues`, `robustStationaryOptVal_eq_altBilinearSOCPOptVal`): under Assumption 2 ($\gamma^T (I - \alpha P_{\min})^{-1} > 0$) and Assumption 3, the stationary robust CMDP is equivalent to the alternative bilinear–SOCP problem.

4. **Machine Replacement Model (Section 4)**:
   - Formalization of the $n$-state ($n \ge 7$), 2-action machine replacement observed transition matrices $\bar{P}(a^1), \bar{P}(a^2)$ (`mrObservedProb`, verified entry-for-entry for $n = 7$ in `mrObservedProb_seven_a0` and `mrObservedProb_seven_a1`) and generalized uncertainty set $\mathfrak{U}$ (`mrUncertaintySet`), proved strictly SOC feasible (`mrUncertaintySet_isStrictlySOCFeasible`) via $u_0 = 0$ for any $y(s) > 0$.
   - Instantiation on the $n = 7$, $\alpha = 0.6$, $\xi_1 = 170$ parameters (`mrCMDP7`, `mrCMDP7_startS1`) of both **Theorem 1** (`mrCMDP7_eq_bilinearSOCP`) and **Appendix A Theorem 2** (`mrCMDP7_startS1_eq_altBilinearSOCP`, verifying $\gamma^T (I - \alpha P_{\min})^{-1} > 0$ for $\gamma = e_{s^1}$ and $\sigma \in [0, 0.3]$).
   - *Scope note*: The numerical Gurobi solver tables and plots in Section 4 (`Table 1` and `Figure 1`, solved under wall-clock time limits) are empirical solver benchmarks and are outside the formal theorem scope.

## Module & Source Correspondence

| Source Location (`sn-article.tex`) | Mathematical Content | Lean Module (`Papers.arxiv_2503_12238`) |
|:--- |:--- |:--- |
| Section 2 (lines 193–275) | Discounted CMDP, trajectory measures, occupancy polytope, classical LP equivalence | `ClassicalCMDP.lean` |
| Section 3.1 (lines 277–349) | Generalized uncertainty set $\mathfrak{U}$, robust CMDP, Lemma 1 inner SOCP | `InnerSOCP.lean` |
| Remark 1 (lines 350–368) | Lower-envelope matrix $P_{\min}$, $M$-matrix comparison, irreducibility criterion | `InnerSOCP.lean` (`PaperLib.LinearAlgebra.Matrix.InverseMMatrix`) |
| Section 3.2 (lines 369–407) | Strict conic feasibility (Assumption 3), Theorem 1 bilinear–SOCP reformulation | `BilinearSOCP.lean` (`PaperLib.Optimization.Conic.SecondOrderProgram`) |
| Section 4 (lines 410–579) | Machine replacement kernels $\bar{P}$, $\mathfrak{U}$, strict SOC feasibility, $n=7$ instances | `MachineReplacement.lean` |
| Appendix A (lines 600–637) | Assumption 2 ($\gamma^T (I - \alpha P_{\min})^{-1} > 0$), Lemma 2, Theorem 2 | `InnerSOCP.lean`, `BilinearSOCP.lean` |
| Appendix B (lines 643–691) | Lagrangian derivation of the inner SOCP dual | `BilinearSOCP.lean` |
