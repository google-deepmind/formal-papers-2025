# An Equivalence Result on the Order of Differentiability in Frobenius' Theorem (`arXiv:2512.24218v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuhki Hosoya, *"An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"* (`arXiv:2512.24218v3`, DOI `10.23952/cot.2027.11`, compiled TeX source `LI4.tex`, 871 lines).

All definitions, propositions, lemmas, theorems, corollaries, and counterexamples are proved inside `namespace Papers.arxiv_2512_24218.TotalDiffEq` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

---

## Source & Attribution

- **Title**: *An Equivalence Result on the Order of Differentiability in Frobenius' Theorem*
- **Author(s)**: Yuhki Hosoya
- **Copyright**: Copyright © 2026 Yuhki Hosoya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24218 (`arXiv:2512.24218v3`); DOI: https://doi.org/10.23952/cot.2027.11; Y. Hosoya, An equivalence result on the order of differentiability in Frobenius' theorem, Communications in Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Formalization Notes

- **Lemma 5 boundary domain guard**: In Lemma 5 (`LevelSetGraph.lean`, `LI4.tex:312`), the Lean statement explicitly includes domain membership of the boundary endpoints `joinLast y (coordLast xStar ± ε) ∈ V` alongside `openBox xStar ε ⊆ V`, matching the paper's evaluation of `u(\tilde{x}, x_n^* \pm \varepsilon)` where `u : V → ℝ`.

---

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, regularity remark, and appendix counterexample in `LI4.tex` (`arXiv:2512.24218v3`, 871 lines) is formalized faithfully under standard Lean axioms. In Lemma 5 (`LI4.tex:312`), explicit domain membership of the boundary endpoints `(\tilde{x}, x_n^* \pm \varepsilon) \in V` is included alongside `openBox xStar ε ⊆ V` as a non-totalizing domain guard matching the paper's evaluation of `u(\tilde{x}, x_n^* \pm \varepsilon)`.

---

## Module Architecture

| Module | Source Coverage (`LI4.tex`) | Key Declarations (`Papers.arxiv_2512_24218.TotalDiffEq`) |
|:--- |:--- |:--- |
| `EuclideanDefs.lean` | §2.1–§2.2 (lines 97–110, 137, 197) | `eVec`, `swapCoordLIE`, `projInit`, `coordLast`, `joinLast`, `openBox`, `closedBox`, `nonnegOrthant`, `posOrthant`, `VecLE`, `VecLeNe`, `VecStrictLt`, `IsMonotoneTransformOn`, `locallyLipschitzOn_iff_forall_isCompact`, `LocallyLipschitzOn.ae_differentiableAt_of_isOpen` |
| `SubmanifoldDefs.lean` | §2.3 (lines 116–130) | `IsEuclideanSubmanifold`, `euclideanTangentSpace`, `IsNormalVectorField`, `isPathConnected_iff_isConnected_of_isEuclideanSubmanifold`, `IsEuclideanSubmanifold.exists_slice_chart`, `isEuclideanSubmanifold_levelSet_of_gradient_ne_zero`, `isEuclideanSubmanifold_graph_joinLast`, `exists_smul_of_orthogonal_codim_one` |
| `Defs.lean` | §2.5, §3.1–§3.2, §4 (lines 63–74, 141–262, 481–631) | `StrictQuasiconvexOn`, `subdiffOn`, `exists_hyperplane_sep_of_disjoint_convex`, `exists_supporting_hyperplane_of_mem_frontier`, `IsClassicalTDESolution`, `IsNormalSolution`, `IsRegularSolution`, `SatisfiesJacobi`, `IsNikliborcIntegrable`, `HasLocalSemimonotoneField`, `HasNonnegTangentialLimsup`, `AllRegularSolutionsQuasiconvex`, `HasLocalStrictSemimonotoneField`, `HasPosTangentialLimsup`, `AllRegularSolutionsStrictQuasiconvex` |
| `NormalSolutionLemmas.lean` | §3.1 Proposition 1; §3.2 Lemma 1 & dichotomy (lines 177–225, 677) | `isNormalSolution_of_isClassicalTDESolution`, `exists_contDiffOn_multiplier_of_isNormalSolution`, `exists_classicalTDESolution_of_isNormalSolution`, `isMonotoneIntervalOn_line_of_isNormalSolution`, `exists_strictMonoOn_line_iff_forall_of_isConnected`, `isRegularSolution_or_neg` |
| `JacobiIntegrability.lean` | §3.2 Lemma 3, Lemma 4, mollifier commutator (lines 227–307) | `satisfiesJacobiAt_tfae`, `nikliborcRatioField`, `satisfiesJacobiAt_iff_satisfiesNikliborcAt_ratio`, `satisfiesJacobi_iff_isNikliborcIntegrable_ratio`, `exists_smooth_approx_of_isNikliborcIntegrable` |
| `NikliborcPDE.lean` | §3.2 Lemma 2 (Eqs. (4)–(5)) & `C^k → C^{k+1}` bootstrap (lines 233–245) | `IsNikliborcPDESolution`, `IsRadialODESolutionOnUnit`, `eqOn_of_isNikliborcPDESolution`, `exists_isNikliborcPDESolution_iff`, `eq_one_of_isNikliborcPDESolution`, `contDiffOn_succ_of_isNikliborcPDESolution`, `contDiffOn_succ_of_isNikliborcPDESolution_enat` |
| `ParametrizedRadialODE.lean` | §3.3 Eq. (8), §3.4 Eq. (9) (lines 350–357, 420–465) | `exists_paramRadialODE_lipschitzOn`, `exists_paramRadialODE_contDiffOn`, `exists_paramRadialODE_contDiffOn_nat` |
| `LevelSetGraph.lean` | §3.2 Lemma 5 (Eq. (7)) & Jacobi necessity (lines 310–336, 417–418) | `exists_levelSetGraph_of_isNormalSolutionAround`, `satisfiesJacobiAt_of_isNormalSolutionAround_of_differentiableAt`, `satisfiesJacobi_of_forall_exists_isNormalSolutionAround` |
| `InvarianceLevelSets.lean` | §3.3 Proposition 2; Corollary 1 (lines 342–382) | `exists_isIncreasingTransformOn_of_isRegularSolutionAround`, `exists_isMonotoneTransformOn_of_isNormalSolutionAround`, `isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets`, `isMonotoneTransformOn_of_isNormalSolution_of_isConnected_levelSets` |
| `OrthantInvariance.lean` | §3.3 Corollary 2 (lines 384–399) | `isIncreasingVecOn_of_isRegularSolution_of_nonnegOrthant`, `isConnected_levelSet_of_isNormalSolution_of_nonnegOrthant`, `isIncreasingTransformOn_of_isRegularSolution_of_nonnegOrthant`, `isMonotoneTransformOn_of_isNormalSolution_of_nonnegOrthant` |
| `ImplicitRadialInversion.lean` | §3.4 Proof of Theorem 1 (lines 427–465) | `exists_implicit_of_lowerBound_lip_cd`, `levelSet_submanifold_and_normal_of_radial`, `exists_isRegularSolutionAround_of_lastCoord_bound` |
| `FrobeniusConstruction.lean` | §3.4 Proof of Theorem 1 (`g_n ≠ 0` case, lines 417–465) | `exists_isRegularSolutionAround_contDiffOn_lastCoord` |
| `FrobeniusTheorem.lean` | §1 (line 84), §3.4 Theorem 1 & Remark (lines 410–467) | `exists_isRegularSolutionAround_contDiffOn`, `frobenius_iff_satisfiesJacobi`, `satisfiesJacobi_iff_forall_satisfiesJacobiAt_of_contDiffOn_one`, `exists_contDiffOn_isNormalSolutionAround_of_satisfiesJacobi`, `satisfiesJacobi_iff_forall_exists_contDiffOn_isNormalSolutionAround`, `satisfiesJacobi_iff_forall_exists_contDiffOn_succ_isNormalSolutionAround`, `forall_satisfiesJacobiAt_iff_forall_exists_contDiffOn_succ_isNormalSolutionAround`, `isEuclideanSubmanifold_levelSet_of_isNormalSolution` |
| `OptimizationKKT.lean` | §4 Theorem 2 (Eqs. (11)–(12)) & half-space lemmas (lines 481–541, 567–574, 634–641) | `quasiconvex_tde_kkt_iff`, `quasiconvex_tde_kkt_exists_subgradient_iff`, `isMinOn_halfspace_of_quasiconvex_regularSolution`, `le_of_inner_ge_of_quasiconvex_regularSolution`, `lt_of_inner_ge_of_strictQuasiconvex_regularSolution` |
| `QuasiconvexCriteria.lean` | §4 Theorem 3; Proposition 3 core equivalences (lines 545–657) | `hasNonnegTangentialLimsup_of_hasLocalSemimonotoneField`, `allRegularSolutionsQuasiconvex_of_hasNonnegTangentialLimsup`, `tfae_quasiconvex_criteria_of_forall_exists`, `allRegularSolutionsStrictQuasiconvex_of_hasLocalStrictSemimonotoneField`, `allRegularSolutionsStrictQuasiconvex_of_hasPosTangentialLimsup`, `tfae_strictQuasiconvex_criteria_of_forall_exists` |
| `FrobeniusCorollaries.lean` | §4 Theorem 3; Proposition 3 (lines 545–657) | `tfae_quasiconvex_criteria`, `localSemimonotone_iff_quasiconvex`, `nonnegTangentialLimsup_iff_quasiconvex`, `localSemimonotone_iff_nonnegTangentialLimsup`, `tfae_strictQuasiconvex_criteria`, `localStrictSemimonotone_iff_strictQuasiconvex`, `hasLocalStrictSemimonotoneField_of_hasPosTangentialLimsup`, `strictQuasiconvex_criteria` |
| `Counterexamples.lean` | Appendix A.1 (Debreu, lines 664–682) | `constOn_comp_of_isNormalSolution_of_inner_deriv_eq_zero`, `debreuField`, `debreuSol`, `debreuDomain`, `isRegularSolutionAround_zero_debreuSol`, `not_exists_contDiffOn_two_isNormalSolutionAround_debreuField` |
| `ArrowEnthovenCounterexample.lean` | Appendix A.2 (Arrow–Enthoven, lines 684–802) | `aeField`, `aeSol`, `isRegularSolution_aeSol`, `quasiconvexOn_aeSol`, `quasiconvexOn_of_isNormalSolution_aeField`, `not_exists_convex_isNormalSolution_aeField`, `arrowEnthoven_counterexample` |
| `KatznerCounterexample.lean` | Appendix A.3 (Katzner, lines 803–820) | `katznerField`, `katznerSol`, `isRegularSolution_katznerSol`, `strictQuasiconvexOn_katznerSol`, `hasLocalStrictSemimonotoneField_katznerField`, `not_hasPosTangentialLimsup_katznerField`, `katzner_counterexample` |
