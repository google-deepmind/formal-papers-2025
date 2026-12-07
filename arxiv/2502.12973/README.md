# Optimizing Social Network Interventions via Hypergradient-Based Recommender System Design

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, sensitivity calculus, optimization algorithms, and analytical case studies from Marino Kühne, Panagiotis D. Grontas, Giulia De Pasquale, Giuseppe Belgioioso, Florian Dörfler, and John Lygeros, *Optimizing Social Network Interventions via Hypergradient-Based Recommender System Design* (`arXiv:2502.12973v1`).

## Source & Attribution

- **Title**: *Optimizing Social Network Interventions via Hypergradient-Based Recommender System Design*
- **Author(s)**: Marino Kühne, Panagiotis D. Grontas, Giulia De Pasquale, Giuseppe Belgioioso, Florian Dörfler, John Lygeros
- **Copyright**: Copyright © 2025 Marino Kühne, Panagiotis D. Grontas, Giulia De Pasquale, Giuseppe Belgioioso, Florian Dörfler, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12973 (`arXiv:2502.12973v1`); arXiv cs.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, propositions, lemmas, algorithms, and analytical theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2502_12973`:

- **Lower-level Friedkin–Johnsen opinion dynamics (Section 2.1)**: Feasible nonnegative self-loop-free weight domain $\mathcal{B}$, reduced off-diagonal edge parameterization ($m = n(n-1)$), strict row diagonal dominance and invertibility of $A(w)$ (Proposition 2.1), equivalence between discrete-time FJ fixed points and $A(w)y = s$, invariance of $[-1, 1]$, and global geometric convergence of FJ trajectories to $y^\star(w) = A(w)^{-1} s$.
- **Implicit sensitivity & equilibrium backpropagation (Sections 2.2, 3.1, 3.2, Appendix 6.1)**: Smooth objective and convex constraint assumptions (Assumptions 2.2–2.3), bilevel-to-single-level reduction, partial Jacobians $J_1 F(w, y)$ and $J_2 F(w, y) = A(w)$ and their continuity (Lemma 6.1), $C^1$ regularity of $y^\star(\cdot)$ and the sensitivity Jacobian $Jy^\star(w) = -J_2 F(w, y^\star(w))^{-1} J_1 F(w, y^\star(w))$ (Proposition 3.1), hypergradient chain rule, and single-solve transposed adjoint backpropagation.
- **Euclidean projection & `BeeRS` algorithm (Section 1 Notation, Section 3.2, Algorithm 1)**: Existence, uniqueness, variational inequality characterization, minimum-distance optimality, fixed-point property, and nonexpansiveness of $\Pi_{\mathcal{W}}$ on nonempty closed convex sets; projected gradient descent with momentum (`BeeRS`), relative objective stopping ratio, feasibility invariance, closed-form momentum accumulation, and first-order variational stationarity at fixed points.
- **Case studies, `NAD` comparison, and 2-node analytical proof (Section 4, Appendix 6.7)**: News-agency polarization minimization and equilibrium neutrality preservation ($y^\star_\zeta(w) = 0$), disagreement and empirical polarization objectives, admissibility of Frobenius and out-degree constraints, Network Administrator Dynamics (`NAD`, Algorithm 2), and complete analytical proof of the 2-node comparison showing `NAD` selects $w = 0.8$ (increasing disagreement from $1/9$ to $20/169$) while `BeeRS` moves to $w = 1.2$ (attaining the global minimum disagreement $30/289$).

Empirical runtime benchmarks and numerical simulations on the DBLP and Reddit datasets (Sections 4.1.2, 4.2, 4.3.3, Appendices 6.2–6.6) are experimental measurements rather than formal mathematical claims and are outside the formalization scope.

## Module & Paper Correspondence

| Lean Module | Source Section / Item | Formalized Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.12973/OpinionDynamics.lean` | Section 2.1, Eq. (1)–(2), Proposition 2.1 | `weightDomain`, `OffDiag`, `embedWeights`, `fjMatrix`, `isUnit_fjMatrix_of_mem_weightDomain`, `fjStep`, `fjOrbit`, `eqOpinion`, `eqOpinion_unique`, `eqOpinion_mem_Icc`, `fjOrbit_tendsto_eqOpinion` |
| `Papers/arxiv-2502.12973/Sensitivity.lean` | Sections 2.2, 3.1, 3.2, Appendix 6.1, Assumptions 2.2–2.3, Proposition 3.1, Lemma 6.1, Eq. (3)–(6), (8)–(11) | `IsSmoothObjective`, `IsAdmissibleConstraintSet`, `bilevelFeasibleSet`, `reducedObjective`, `fjResidual`, `fjJac1`, `fjJac2`, `continuous_fjJac1`, `contDiffAt_eqOpinionReduced`, `coordJacobian_eqOpinionReduced`, `hypergrad`, `adjointVec`, `hypergrad_eq_chainRule`, `hypergrad_eq_adjoint` |
| `Papers/arxiv-2502.12973/Algorithm.lean` | Section 1 Notation, Section 3.2, Algorithm 1 (`BeeRS`), Eq. (7) | `euclidProj`, `euclidProj_mem`, `euclidProj_inner_le_zero`, `eq_euclidProj_iff`, `euclidProj_nonexpansive`, `beersStep`, `beersOrbit`, `beersRelTol`, `beersOrbit_weight_mem`, `beersOrbit_momentum_succ`, `beersOrbit_stationary_of_fixed` |
| `Papers/arxiv-2502.12973/Applications.lean` | Sections 4.1, 4.3, Appendix 6.7, Algorithm 2 (`NAD`), Eq. (12)–(14) | `polarizationObj`, `newsAgencyConstraintSet`, `eqOpinionReduced_newsAgency_eq_zero`, `disagreementObj`, `empiricalPolarization`, `frobConstraintSet`, `frobDegreeConstraintSet`, `IsNadStep`, `IsNadOrbit` |
| `Papers/arxiv-2502.12973/TwoNodeExample.lean` | Section 4.3.2 | `toyPrejudice`, `symTwoNodeWeight`, `toyConstraintSet`, `eqOpinionReduced_symTwoNodeWeight`, `hypergrad_disagreementObj_symTwoNodeWeight_one`, `toyExample_nad_unique_minimizer`, `toyExample_beers_oneStep`, `toyExample_disagreement_comparison` |
| `Papers/arxiv-2502.12973.lean` | Full paper umbrella | Re-exports all five modules in `namespace Papers.arxiv_2502_12973` |
