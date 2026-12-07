# Strata of Ecological Coexistence via Grassmannians (`arXiv:2509.00165`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, theorems,
corollaries, algorithm termination and soundness/completeness proofs, impossibility certificates,
and explicit sample-point verifications in *Strata of Ecological Coexistence via Grassmannians*
(`arXiv:2509.00165`, compiled source `main_update.tex`, dated 2025-08-29).

All formalizations are placed inside `namespace Papers.arxiv_2509_00165` and built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.IsHurwitzStable`,
`Polynomial.hurwitzDet`, `Matrix.principalMinor`, `TauCeti.IsSemialgebraic`, `Grassmannian`,
`Matrix.pluckerMinor`, `OrientedMatroid.Chirotope`), together with the general-degree real
Routh–Hurwitz determinant criterion proved under standard Lean axioms in
`PaperLib.Analysis.Complex.FrankRouthHurwitz.HurwitzDeterminant`. Five source statement
discrepancies in `main_update.tex` are repaired and documented with machine-checked
counterexamples on genuine carriers in [Formalization Notes](#formalization-notes) and `Errata.lean`.

## Source & Attribution

- **Title**: *Strata of Ecological Coexistence via Grassmannians*
- **Author(s)**: Türkü Özlüm Çelik, Pierre A. Haas, Georgy Scholten, Kexin Wang, Giulio Zucal
- **Copyright**: Copyright © 2025 Türkü Özlüm Çelik, Pierre A. Haas, Georgy Scholten, Kexin Wang, Giulio Zucal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00165 (`arXiv:2509.00165v1`); arXiv math.AG (2025), dated 2025-08-29 (`main_update.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2509_00165/Basic.lean`: Generalized Lotka–Volterra vector field
  (`lvVectorField`), steady state (`steadyState`), Jacobian (`jacobian`, proved equal to the
  Fréchet derivative `hasFDerivAt_lvVectorField`), adjugate normalization (`adjSteadyState`,
  `adjJacobian`), Theorem 2.1 (`routhHurwitz_criterion`), Definitions 2.2–2.3
  (`feasibleStableStratum`, `isSemialgebraic_feasibleStableStratum`,
  `isOpen_feasibleStableStratum`, `coexistenceLocus`, `pairwise_disjoint_feasibleStableStratum`,
  `IsImpossibleEcology`), diagonal rescaling and permutation symmetries, Example 1.1
  (`feasibleStable_fin_two_iff`, `obligateMutualism2_impossible`), and Example 2.5
  (`obligateMutualism3_impossible`).
- `Papers/arxiv_2509_00165/Grassmannian.lean`: Parameter matrix `M = [diag(a) | B]`
  (`paramMatrix`), Grassmannian map (`ecologicalSubspace`), Plücker coordinates
  (`pluckerCoord`), Equations (11)–(12) (`steadyState_eq_sum_pluckerCoord`), Equation (14)
  (`charpoly_jacobian_coeff_eq_sum_principalMinor`), repaired Equations (15)–(16)
  (`pluckerCoord_paramMatrix_mixedBasis`, `charpoly_jacobian_coeff_eq_sum_pluckerCoord`), and
  repaired Theorem 3.1 (`exists_mem_feasibleStableStratum_iff_grassmannian`).
- `Papers/arxiv_2509_00165/SignCompletion.lean`: Partial sign assignment (Definition 3.2, repaired
  Equation (18), `partialSignAssignment`), oriented 3-term Grassmann–Plücker relations
  (Equation (19), `SatisfiesGrassmannPlucker3`), feasibility and stability sign conditions
  (`SatisfiesFeasibilitySigns`, `SatisfiesStabilitySigns`), Corollary 3.3
  (`validSignCompletion_of_paramMatrix`), and valid sign completions (Definition 3.4,
  `IsValidSignCompletion`, `isImpossibleEcology_of_no_validSignCompletion`).
- `Papers/arxiv_2509_00165/Algorithm.lean`: Partial sign maps (`PartialSignMap`, Equation (21)),
  Algorithm 1 (`propagateSignForBasis`, `propagate`, `branchAndComplete`, `completeSignPattern`),
  Theorem 4.2 (`termination_depth_le`, `termination_depth_le_choose`), soundness and completeness
  (`mem_completeSignPattern_iff`, `isImpossibleEcology_of_completeSignPattern_nil`), and verified
  refutation trees (`RefutationTree`, `isImpossibleEcology_of_verifyRefutationTree`).
- `Papers/arxiv_2509_00165/Networks.lean`: Colored complete-graph encoding of ecological networks
  (`PairInteraction`, `EcologicalNetwork`), Figure 1 (`fig1Network5`), all Figure 2 `n = 4`
  networks (`fig2Boxed1..3`, `fig2Unboxed1..2`, `fig2Asym0..5`), all four impossible `n = 3`
  networks (`obligateMutualism3Graph`, `compTwoObligateMutualists3`, `facultativePredation3`,
  `obligateCyclicPredation3`), and a kernel-verifiable bitmask refutation engine (`MaskTree`,
  `no_validSignCompletion_of_verifyMaskTree`, `isImpossibleEcology_of_verifyMaskTree`).
- `Papers/arxiv_2509_00165/MaskGP3.lean`: Soundness of bitmask-based 3-term Grassmann–Plücker
  checking (`checkGP3Mask_sound`), valid-completion checking (`checkValidCompletionMask_sound`),
  and uniqueness checking (`eq_chiOfPosMask_of_checkStepsDeterminePosMask`).
- `Papers/arxiv_2509_00165/Impossibility.lean`: Example 3.5 (`pluckerCoord_paramMatrix_fin_three`,
  `example3_5_feasibility_identities`, `example3_5_partial_table_realizable`,
  `no_validSignCompletion_obligateMutualism3`, `obligateMutualism3_impossible_via_grassmannian`),
  Theorem 5.1 (`fig2Boxed1_impossible`, `fig2Boxed2_impossible`, `fig2Boxed3_impossible`,
  `thm_impossible4`), valid sign completions for both unboxed symmetric `n = 4` patterns
  (`fig2Unboxed1_has_validSignCompletion`, `fig2Unboxed2_has_validSignCompletion`), Example 5.2
  (`facultativePredation3_unique_completion`, `facultativePredation3_table`,
  `facultativePredation3_plucker_rewrite_1`, `facultativePredation3_plucker_rewrite_2`,
  `facultativePredation3_impossible`), and the full `n = 3` impossibility classification
  (`compTwoObligateMutualists3_impossible`, `obligateCyclicPredation3_unique_completion`,
  `obligateCyclicPredation3_impossible`, `four_impossible_ecologies_fin_three`).
- `Papers/arxiv_2509_00165/CompletionCounts.lean`: Chirotope completion predicate
  (`IsDetPosChirotopeCompletion`), canonical `420`-triple GP3 checker (`checkGP3Fast4`,
  `checkValidCompletionMaskFast4_sound`, `checkDetPosChirotopeMask4_sound`), and verified exact
  enumeration / safe-cube partition verifiers (`MaskEnumTree`, `verifyValidEnumCount`,
  `natCard_validSignCompletion_eq_of_verifyValidEnumCount`, `verifyDetPosEnumCount`,
  `natCard_detPosChirotopeCompletion_eq_of_verifyDetPosEnumCount`, `CubeCert`,
  `le_natCard_validSignCompletion_of_verifyCubeCertCount`).
- `Papers/arxiv_2509_00165/UnboxedCounts.lean`: Exact enumeration certificates proving that
  both unboxed symmetric `n = 4` patterns admit **exactly 64** valid sign completions
  (`fig2Unboxed1_validSignCompletion_card`, `fig2Unboxed2_validSignCompletion_card`).
- `Papers/arxiv_2509_00165/ChirotopeCounts1.lean` & `ChirotopeCounts2.lean`: Exact enumeration
  certificates proving that with feasibility and higher stability checks disabled (`det(B) > 0`
  and 3-term GP relations only), `fig2Unboxed1` and `fig2Unboxed2` each admit **exactly 256**
  completions (`fig2Unboxed1_detPosChirotopeCompletion_card`,
  `fig2Unboxed2_detPosChirotopeCompletion_card`).
- `Papers/arxiv_2509_00165/AsymCounts.lean`: Safe-cube partition certificates proving that all
  six asymmetric `n = 4` networks from Figure 2 admit strictly more than `1000` valid sign
  completions (`fig2Asym0_gt_thousand_completions`..`fig2Asym5_gt_thousand_completions`,
  `fig2Asym_gt_thousand_completions`).
- `Papers/arxiv_2509_00165/SamplePoints.lean`: Section 6 complete `n = 2` feasibility–stability
  classification (`nonempty_feasibleStableStratum_fin_two_iff`,
  `nonempty_feasibleStableStratum_fin_two_iff_perm`, `exists_mem_and_notMem_allPos2`), all six
  irreducible `n = 3` sample points from Table 2 (`irred3Sample_1_mem`..`irred3Sample_6_mem`),
  and the irreducible `n = 4` sample point (`irred4Sample_mem`).
- `Papers/arxiv_2509_00165/HypersurfaceRegions2.lean`: Exact topological and combinatorial
  classification of the `n = 2` hypersurface arrangement complement (`Arrangement2`), proving
  path-connectivity of every realizable 8-sign chamber (`isPathConnected_regionFiber2`), the
  connected-component bijection (`connectedComponentsArrangement2Equiv`), exact global counts
  `72` / `8` / `2` / `32` (`card_connectedComponents_arrangement2`,
  `card_connectedComponents_arrangement2_feasibleStable`,
  `card_connectedComponents_arrangement2_allNeg`,
  `card_connectedComponents_arrangement2_realizablePat_fail`), bridges to Lotka–Volterra
  feasibility and stability (`isFeasibleSign2_iff_adjSteadyState`,
  `isFeasibleStableSign2_iff`), and the full Table 1 region-count classification
  (`table1_exact_counts2`).
- `Papers/arxiv_2509_00165/Errata.lean`: Compiling counterexamples on genuine carriers for all
  five compiled-TeX discrepancies documented in [Formalization Notes](#formalization-notes).
- `PaperLib/Analysis/Complex/FrankRouthHurwitz/HurwitzDeterminant.lean`: General-degree real
  Hurwitz matrices, Hurwitz determinants, and the full Routh–Hurwitz criterion
  (`Polynomial.isHurwitzStable_iff_forall_hurwitzDet_pos`,
  `Matrix.isHurwitzStable_iff_forall_hurwitzDet_pos`) proved directly under standard Lean axioms.

## Paper-to-Lean Correspondence

| Compiled source (`main_update.tex`) | Lean declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| Eqs. (1)–(4) (`eq:LotkaVolterra`, `eq:LotkaVolterraComponent`, `eq:steadyLotka`, `eq:Jac`, L157–172) | `lvVectorField`, `steadyState`, `IsFeasible`, `jacobian`, `hasFDerivAt_lvVectorField` (`Basic.lean`) | Faithful |
| Eq. (5) (`eq:steadyLotkaadjugate`, L175–177) | `adjSteadyState`, `adjJacobian`, `feasibleStable_iff_adj` (`Basic.lean`) | Faithful |
| Example 1.1 (`ex:n2`, L199–218) | `feasibleStable_fin_two_iff`, `obligateMutualism2_impossible` (`Basic.lean`); `erratum_ex1_1_universal_trace_neg`, `erratum1_*` (`Errata.lean`) | Trace sign repaired (Discrepancy 1) |
| Theorem 2.1 (`thm:Routh`, Eqs. (6)–(7), L241–288) | `Polynomial.isHurwitzStable_iff_forall_hurwitzDet_pos` (`HurwitzDeterminant.lean`); `routhHurwitz_criterion` (`Basic.lean`) | Faithful |
| Definition 2.2 (`def:FSstratum`, Eq. (8), L291–310) | `EcologySignPattern`, `HasSignPattern`, `feasibleStableStratum`, `isSemialgebraic_feasibleStableStratum`, `isOpen_feasibleStableStratum` (`Basic.lean`) | Faithful |
| Definition 2.3 (`def:stratification`, L319–332) & Problem 2.4 (`prob:feasible_ecology`, L334–337) | `coexistenceLocus`, `pairwise_disjoint_feasibleStableStratum`, `IsImpossibleEcology` (`Basic.lean`) | Faithful |
| Example 2.5 (`ex:n_3`, L352–355) | `obligateMutualism3_impossible` (`Basic.lean`) | Faithful |
| Eqs. (9)–(12) (`eq:parameter_pipeline`, `eq:param_matrix`, `eq:xstar_global`, `eq:feasibility_global`, L370–409) | `paramMatrix`, `ecologicalSubspace`, `pluckerCoord`, `steadyState_eq_sum_pluckerCoord` (`Grassmannian.lean`) | Faithful |
| Eqs. (13)–(16) (`eq:charpolyJacobian`, `eq:charpolyCoeff`, `eq:pluckerMinorRelation`, `eq:stability_plucker_global`, L413–428) | `charpoly_jacobian_coeff_eq_sum_principalMinor`, `pluckerCoord_paramMatrix_mixedBasis`, `charpoly_jacobian_coeff_eq_sum_pluckerCoord` (`Grassmannian.lean`); `erratum2_eq15_*`, `erratum2_eq16_*` (`Errata.lean`) | Complement swap `I ↔ Iᶜ` in Eqs. (15)–(16) repaired (Discrepancy 2) |
| Theorem 3.1 (`prop:toalgebraicGrassmannian`, Eq. (17), L442–477) | `exists_mem_feasibleStableStratum_iff_grassmannian` (`Grassmannian.lean`); `erratum3a_*`, `erratum3b_*` (`Errata.lean`) | Sign `(-1)^(n-i)` and lifted `(L, a)` dependence repaired (Discrepancy 3) |
| Definition 3.2 (`def:partial_sign`, Eq. (18), L479–485) | `partialSignAssignment`, `partialSignAssignment_eq_some_iff` (`SignCompletion.lean`) | Alternating sign `(-1)^(n-i)` repaired (Discrepancy 3a) |
| Eq. (19) (`ineq:3_term_gr_pl`, L493–500), Corollary 3.3 (`thm:comb_grass_gs`, L505–515), Definition 3.4 (`def:signcompletion`, L519–526) | `SatisfiesGrassmannPlucker3`, `SatisfiesFeasibilitySigns`, `SatisfiesStabilitySigns`, `IsValidSignCompletion`, `validSignCompletion_of_paramMatrix`, `isImpossibleEcology_of_no_validSignCompletion` (`SignCompletion.lean`) | Faithful |
| Example 3.5 (`ex:n_3Continued`, Eq. (20), L561–632) | `pluckerCoord_paramMatrix_fin_three`, `example3_5_feasibility_identities`, `example3_5_partial_table_realizable`, `no_validSignCompletion_obligateMutualism3`, `obligateMutualism3_impossible_via_grassmannian` (`Impossibility.lean`); `erratum4a_*`, `erratum4b_*` (`Errata.lean`) | Local L617 sign and L628 index misprints repaired (Discrepancy 4) |
| Problem 4.1 (`prob:signcompletion`, L669–674), Eq. (21) (`eq:sign_assignement`, L661–666), Algorithm 1 (`alg:propagate_sign`, L683–726) | `PartialSignMap`, `propagateSignForBasis`, `propagate`, `branchAndComplete`, `completeSignPattern`, `mem_completeSignPattern_iff` (`Algorithm.lean`) | Faithful |
| Theorem 4.2 (`thm:termination`, L728–743) | `termination_depth_le`, `termination_depth_le_choose` (`Algorithm.lean`) | Faithful |
| Figures 1–2 (`fig:Pierregraph`, `fig:n4impossible`, L764–830, L847–1048) | `fig1Network5`, `fig2Boxed1..3`, `fig2Unboxed1..2`, `fig2Asym0..5` (`Networks.lean`) | Faithful |
| Theorem 5.1 (`thm:impossible4`, L834–839) | `fig2Boxed1_impossible`, `fig2Boxed2_impossible`, `fig2Boxed3_impossible`, `thm_impossible4` (`Impossibility.lean`) | Faithful |
| Section 5 `n = 3` & unboxed/asymmetric `n = 4` counts (L841–845) | `compTwoObligateMutualists3_impossible`, `obligateCyclicPredation3_unique_completion`, `obligateCyclicPredation3_impossible`, `four_impossible_ecologies_fin_three`, `fig2Unboxed1_has_validSignCompletion`, `fig2Unboxed2_has_validSignCompletion` (`Impossibility.lean`); `fig2Unboxed1_validSignCompletion_card`, `fig2Unboxed2_validSignCompletion_card` (`UnboxedCounts.lean`); `fig2Unboxed1_detPosChirotopeCompletion_card` (`ChirotopeCounts1.lean`); `fig2Unboxed2_detPosChirotopeCompletion_card` (`ChirotopeCounts2.lean`); `fig2Asym0..5_gt_thousand_completions`, `fig2Asym_gt_thousand_completions` (`AsymCounts.lean`) | Faithful (exact `64` / `256` counts and `> 1000` bounds machine-verified) |
| Example 5.2 (`Ex:N3Continued_second`, L1050–1115) | `facultativePredation3_unique_completion`, `facultativePredation3_table`, `facultativePredation3_plucker_rewrite_1`, `facultativePredation3_plucker_rewrite_2`, `facultativePredation3_impossible` (`Impossibility.lean`) | Faithful |
| Section 6 diagonal reduction & `n = 2` classification (`table:2by 2`, L1127–1170) | `mem_feasibleStableStratum_mul_diagonal_iff`, `exists_diag_one_of_mem_feasibleStableStratum` (`Basic.lean`); `nonempty_feasibleStableStratum_fin_two_iff`, `nonempty_feasibleStableStratum_fin_two_iff_perm`, `exists_mem_and_notMem_allPos2` (`SamplePoints.lean`); `card_connectedComponents_arrangement2`, `card_connectedComponents_arrangement2_feasibleStable`, `card_connectedComponents_arrangement2_allNeg`, `card_connectedComponents_arrangement2_realizablePat_fail`, `table1_exact_counts2` (`HypersurfaceRegions2.lean`); `erratum5_*` (`Errata.lean`) | Exact `72` / `8` / `2` / `32` counts & row totals machine-verified; 5 inner cells repaired (Discrepancy 5) |
| Section 6 `n = 3` Table 2 sample points (L1178–1199) & `n = 4` irreducible sample point (L1203–1213) | `irred3Sample_1_mem`..`irred3Sample_6_mem`, `irred4Sample_mem` (`SamplePoints.lean`) | Faithful (all irreducible witnesses verified; empirical `HypersurfaceRegions.jl` `n = 3, 4` run statistics of `1207`/`343`/`30` and `50` trials are numerical software benchmarks) |

## Formalization Notes

This document records five statement discrepancies encountered in the compiled LaTeX source
(`main_update.tex`, `arXiv:2509.00165`, dated 2025-08-29) of
Türkü Özlüm Çelik, Pierre A. Haas, Georgy Scholten, Kexin Wang, and Giulio Zucal,
*Strata of Ecological Coexistence via Grassmannians*. Each entry cites the exact compiled
source location, summarizes the repaired statement used in the Lean 4 formalization, and points
to machine-checked counterexamples on genuine Lotka–Volterra and Grassmannian carriers in
`Papers/arxiv_2509_00165/Errata.lean` satisfying all standing assumptions of the paper
($b_{ii} > 0$, all $a_i, b_{ij} \neq 0$, $\det(\mathbf{B}) > 0$, and feasibility/stability
where applicable).

Note also that for the Section 5 observation (`main_update.tex` L845) that disabling feasibility
and stability checks leaves `256` chirotope completions on each symmetric unboxed `n = 4` ecology,
`IsDetPosChirotopeCompletion` (`CompletionCounts.lean`, proved in `ChirotopeCounts1.lean` and
`ChirotopeCounts2.lean`) explicitly retains the standing $\det(\mathbf{B}) > 0$ orientation
$\chi(\text{rightBasis } 4) = +1$ (the $i = 0$ condition from Eq. (5) and `main_update.tex`
L175, L427) alongside `partialSignAssignment` and the 3-term Grassmann–Plücker relations.

---

### 1. Trace Sign in Example 1.1 (`ex:n2`, `main_update.tex` L200)

- **Compiled source statement (`main_update.tex` L200)**:
  > "Feasibility corresponds to $\mathbf{x}_\star > 0$, or equivalently
  > $\tilde{\mathbf{x}}_\star > 0$, and stability requires both
  > $\mathrm{Tr}(-\mathrm{diag}(\tilde{\mathbf{x}}_\star)\mathbf{B}) > 0$ and
  > $\det(\mathbf{B}) > 0$."
- **Discrepancy**: For a $2 \times 2$ real matrix $J$, Hurwitz stability (all eigenvalues have
  strictly negative real part) holds if and only if $\mathrm{Tr}(J) < 0$ and $\det(J) > 0$.
  Since $\tilde{J} = -\mathrm{diag}(\tilde{\mathbf{x}}_\star)\mathbf{B} = \det(\mathbf{B})\, J$
  with $\det(\mathbf{B}) > 0$, stability requires
  $\mathrm{Tr}(-\mathrm{diag}(\tilde{\mathbf{x}}_\star)\mathbf{B}) < 0$ (equivalently
  $\mathrm{Tr}(\mathrm{diag}(\tilde{\mathbf{x}}_\star)\mathbf{B}) > 0$), rather than $> 0$.
- **Repaired formalization**: `feasibleStable_fin_two_iff` in `Papers/arxiv_2509_00165/Basic.lean`
  characterizes two-species feasibility and Hurwitz stability using
  $0 < (\tilde{\mathbf{x}}_\star)_0$, $0 < (\tilde{\mathbf{x}}_\star)_1$, $0 < \det(\mathbf{B})$,
  and $0 < (\tilde{\mathbf{x}}_\star)_0 b_{11} + (\tilde{\mathbf{x}}_\star)_1 b_{22}$
  (equivalently $\mathrm{Tr}(-\mathrm{diag}(\tilde{\mathbf{x}}_\star)\mathbf{B}) < 0$).
- **Machine-checked counterexamples (`Papers/arxiv_2509_00165/Errata.lean`)**:
  - `erratum_ex1_1_universal_trace_neg` proves that every $(\mathbf{a}, \mathbf{B}) \in
    \mathcal{S}_2(\sigma)$ satisfies $\mathrm{Tr}(-\mathrm{diag}(\tilde{\mathbf{x}}_\star)\mathbf{B}) < 0$.
  - `erratum1_mem`, `erratum1_trace_neg`, and `erratum1_not_trace_pos` exhibit
    $\mathbf{a} = (3, 3)$, $\mathbf{B} = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$
    (with $b_{ii} > 0$, $\det(\mathbf{B}) = 3 > 0$, $\mathbf{x}_\star = (1, 1) > 0$), which
    belongs to $\mathcal{S}_2(\sigma)$ while
    $\mathrm{Tr}(-\mathrm{diag}(\tilde{\mathbf{x}}_\star)\mathbf{B}) = -12 < 0$.

---

### 2. Complement Swap in Equations (15)–(16) (`eq:pluckerMinorRelation`, `eq:stability_plucker_global`, `main_update.tex` L421–428)

- **Compiled source statements (`main_update.tex` L421–428)**:
  - Equation (15) (L423):
    $$p_{[I^{\mathrm{c}},\, n+I]} = (-1)^{\pi(I)} \prod_{j \in I^{\mathrm{c}}} a_j \det(\mathbf{B}_{I^{\mathrm{c}}}),$$
    where $\mathbf{B}_{I^{\mathrm{c}}}$ denotes the submatrix of $\mathbf{B}$ obtained by
    deleting the rows and columns indexed by $I$ (L420).
  - Equation (16) (L427):
    $$c_i = \sum_{\substack{I \subseteq [n] \\ \lvert I \rvert = i}} (-1)^{\pi(I)}
      \prod_{j \in I} a_j \prod_{k \in I^{\mathrm{c}}} (\mathbf{x}_\star)_k \cdot
      \frac{p_{[I^{\mathrm{c}},\, n+I]}}{p_{[1,\dots,n]}}.$$
- **Discrepancy**: Choosing columns $I^{\mathrm{c}}$ from the diagonal left block
  $\mathrm{diag}(\mathbf{a})$ selects the diagonal entries $\{a_j : j \in I^{\mathrm{c}}\}$ and
  eliminates rows $I^{\mathrm{c}}$, leaving the principal submatrix of $\mathbf{B}$ indexed by
  $I$ (not $I^{\mathrm{c}}$). With $\pi(I)$ denoting the inversion number of $[I^{\mathrm{c}}, I]$
  (`main_update.tex` L421), this gives
  $$p_{[I^{\mathrm{c}},\, n+I]} = (-1)^{\pi(I)} \Bigl(\prod_{j \in I^{\mathrm{c}}} a_j\Bigr) \det(\mathbf{B}_I),$$
  or equivalently, exchanging $I$ and $I^{\mathrm{c}}$ (where `shufflePerm I` in Lean sorts $[I, I^{\mathrm{c}}]$,
  corresponding to sign $(-1)^{\pi(I^{\mathrm{c}})}$),
  $$p_{[I,\, n+I^{\mathrm{c}}]} = (-1)^{\pi(I^{\mathrm{c}})} \Bigl(\prod_{j \in I} a_j\Bigr) \det(\mathbf{B}_{I^{\mathrm{c}}}).$$
  Substituting the repaired identity into Equation (14)
  ($c_i = \sum_{\lvert I \rvert = i} \bigl(\prod_{k \in I^{\mathrm{c}}} (\mathbf{x}_\star)_k\bigr) \det(\mathbf{B}_{I^{\mathrm{c}}})$)
  gives
  $$c_i = \sum_{\substack{I \subseteq [n] \\ \lvert I \rvert = i}} (-1)^{\pi(I^{\mathrm{c}})}
    \Bigl(\prod_{j \in I^{\mathrm{c}}} a_j\Bigr)
    \Bigl(\prod_{k \in I^{\mathrm{c}}} (\mathbf{x}_\star)_k\Bigr)
    \frac{p_{[I,\, n+I^{\mathrm{c}}]}}{p_{[1,\dots,n]}}.$$
- **Repaired formalization**: `pluckerCoord_paramMatrix_mixedBasis` and
  `charpoly_jacobian_coeff_eq_sum_pluckerCoord` in `Papers/arxiv_2509_00165/Grassmannian.lean`.
- **Machine-checked counterexamples (`Papers/arxiv_2509_00165/Errata.lean`)**: On
  $\mathbf{a} = (5, 4)$ and $\mathbf{B} = \begin{bmatrix} 2 & 1 \\ 1 & 3 \end{bmatrix}$
  (`erratum2_mem` confirms $(\mathbf{a}, \mathbf{B}) \in \mathcal{S}_2(\sigma)$ with
  $\det(\mathbf{B}) = 5 > 0$ and $\mathbf{x}_\star = (11/5, 3/5) > 0$):
  - `erratum2_eq15_counterexample_empty`: at $I = \emptyset$, $p_{[I^{\mathrm{c}}, 2+I]} = 20 \neq 100$.
  - `erratum2_eq15_counterexample_singleton`: at $I = \{0\}$, $p_{[I^{\mathrm{c}}, 2+I]} = -8 \neq -12$.
  - `erratum2_eq16_counterexample_zero`: at $i = 0$, $c_0 = 33/5 \neq 33/25$.
  - `erratum2_eq16_counterexample_one`: at $i = 1$, $c_1 = 31/5 \neq 39/5$.

---

### 3. Theorem 3.1 (`prop:toalgebraicGrassmannian`, L442–451) and Definition 3.2 (`def:partial_sign`, Eq. (18), L479–485)

### 3a. Missing Alternating Sign $(-1)^{n - i}$ in Item 1 and Equation (18)

- **Compiled source statements (`main_update.tex` L447, L482)**: Both Theorem 3.1 Item 1 and
  Definition 3.2 Equation (18) write
  $$\chi_{T_i \cup \{j\}} = \sigma_{ij} \prod_{k \in [n] \setminus \{i\}} \sigma_k$$
  for $T_i = [n] \setminus \{i\}$, $i \in \{1, \dots, n\}$, and $j \in \{n+1, \dots, 2n\}$.
- **Discrepancy**: Sorting the $n$ column indices $T_i \cup \{n + k\}$ in ascending order
  places column $n + k$ at the end rather than in position $i$, requiring $n - i$ adjacent
  transpositions past $\{i+1, \dots, n\}$. Consequently
  $$p_{T_i \cup \{n+k\}} = (-1)^{n - i}\, b_{ik} \prod_{m \in [n] \setminus \{i\}} a_m,$$
  which agrees with the paper's own explicit formulas in Example 1.1 (L213, e.g. $p_{23} = -a_2 b_{11}$)
  and Example 3.5 (L581–586, e.g. $p_{134} = -a_1 a_3 b_{21}$). Without the $(-1)^{n-i}$ factor,
  literal Items 1 and 2 of Theorem 3.1 are mutually inconsistent even on the nonempty all-positive
  $n = 2$ stratum.
- **Repaired formalization**: `pluckerCoord_paramMatrix_singleReplace` (`Grassmannian.lean`),
  `partialSignAssignment` (`SignCompletion.lean`), and
  `exists_mem_feasibleStableStratum_iff_grassmannian` (`Grassmannian.lean`).
- **Machine-checked counterexamples (`Papers/arxiv_2509_00165/Errata.lean`)**:
  - `erratum3a_singleReplace_sign_mismatch`: for every $(\mathbf{a}, \mathbf{B})$ realizing
    the all-positive $n = 2$ pattern `erratum1Pattern`, $p_{\{2, 3\}} = -a_2 b_{11} < 0$,
    disagreeing with the literal predicted sign $+1$.
  - `erratum3a_literal_item1_item2_inconsistent`: every Plücker vector $p$ satisfying
    $p_{34} > 0$ and the literal Item 1 signs on `erratum1Pattern` fails Item 2 (feasibility of
    coordinate $x_2$), even though $\mathcal{S}_2(\text{erratum1Pattern})$ is nonempty
    (`erratum1_mem`).

### 3b. Dependence of Item 3 Stability on the Lifted Pair $(\mathcal{L}, \mathbf{a})$

- **Compiled source statement (`main_update.tex` L444–450)**: Theorem 3.1 quantifies solely over
  a point $p \in \mathrm{Gr}(n, 2n)$ satisfying Items 1–3, without pairing $p$ with a growth-rate
  vector $\mathbf{a}$ used to evaluate the coefficients $c_i$ in Equation (16). Note that the
  accompanying discussion in Section 3 (L543–546) explicitly observes that stability depends on
  the scaling of the first $n$ columns by $\mathbf{a}$ and therefore refines feasibility on the
  lifted space of pairs $(\mathcal{L}, \mathbf{a})$ rather than on $\mathrm{Gr}(n, 2n)$ alone.
- **Discrepancy**: Left-multiplying $M = [\mathrm{diag}(\mathbf{a}) \mid \mathbf{B}]$ by a
  positive diagonal matrix $\mathrm{diag}(d_1, \dots, d_n)$ fixes the subspace
  $\mathcal{L} \in \mathrm{Gr}(n, 2n)$, rescales every Plücker coordinate by $\prod_i d_i > 0$
  (preserving oriented Plücker coordinates), preserves the sign pattern $\sigma$, and leaves the
  steady state $\mathbf{x}_\star = \mathbf{B}^{-1}\mathbf{a}$ unchanged, yet replaces the
  Jacobian $-\mathrm{diag}(\mathbf{x}_\star)\mathbf{B}$ with
  $-\mathrm{diag}(\mathbf{x}_\star)\mathrm{diag}(\mathbf{d})\mathbf{B}$, which need not remain
  Hurwitz stable for $n \ge 3$.
- **Repaired formalization**: `exists_mem_feasibleStableStratum_iff_grassmannian` in
  `Papers/arxiv_2509_00165/Grassmannian.lean` states the equivalence over lifted pairs
  $(\mathcal{L}, \mathbf{a})$ with $\mathcal{L} \in \mathrm{Gr}(n, 2n)$ and $\mathbf{a}$ having
  sign pattern $\sigma_a$.
- **Machine-checked counterexample (`Papers/arxiv_2509_00165/Errata.lean`)**: The two systems
  $\mathbf{a}_1 = (-5, -2, 3)$, $\mathbf{B}_1 = \begin{bmatrix} 1 & -3 & -3 \\ -2 & 1 & -1 \\ 3 & -1 & 1 \end{bmatrix}$
  and $(\mathbf{a}_2, \mathbf{B}_2) = \mathrm{diag}(1, 10, 1)(\mathbf{a}_1, \mathbf{B}_1)$ both
  satisfy all standing assumptions ($b_{ii} > 0$, $\det > 0$, $\mathbf{x}_\star = (1, 1, 1) > 0$),
  share the exact same sign pattern `erratum3bPattern`, induce the exact same subspace
  $\mathcal{L} \in \mathrm{Gr}(3, 6)$ (`erratum3b_same_ecologicalSubspace`) and positively
  proportional Plücker coordinates with ratio $10 > 0$ (`erratum3b_same_oriented_plucker`), yet
  $(\mathbf{a}_1, \mathbf{B}_1) \in \mathcal{S}_3(\text{erratum3bPattern})$ (`erratum3b_first_mem`)
  whereas $(\mathbf{a}_2, \mathbf{B}_2)$ has characteristic polynomial coefficient $c_1 = -40 < 0$
  and is not stable (`erratum3b_second_feasible_unstable`, `erratum3b_second_notMem`).

---

### 4. Local Sign and Index Misprints in Example 3.5 (`ex:n_3Continued`, `main_update.tex` L617 & L628)

### 4a. Inferred Signs of $\chi_{156}$ and $\chi_{246}$ (L617)

- **Compiled source statement (`main_update.tex` L616–617)**:
  > "From stability, we require $\chi_{456} = +$. Combining this with the oriented
  > Grassmann–Plücker relations (19), we infer the signs $\chi_{156} = +$, $\chi_{246} = -$,
  > $\chi_{345} = -$."
- **Discrepancy**: For three-species obligate mutualism ($a_i < 0$, $b_{ii} > 0$, $b_{ij} < 0$
  for $i \neq j$), the condition $\det(\mathbf{B}) > 0$ ($\chi_{456} = +$) forces all three
  principal $2 \times 2$ minors $B_{11}, B_{22}, B_{33}$ to be strictly positive. Combined with
  the paper's own identities $p_{156} = a_1 B_{11}$, $p_{246} = -a_2 B_{22}$, and
  $p_{345} = a_3 B_{33}$ (L582–584), this yields $\chi_{156} = -$, $\chi_{246} = +$, and
  $\chi_{345} = -$. Notice that $\chi_{345} = -$ is unchanged, so the final contradiction with
  the third feasibility inequality $p_{145} + p_{245} + p_{345} > 0$ (L631) remains valid (and
  similarly the first and second feasibility inequalities fail as well).
- **Repaired formalization and counterexamples**:
  - `erratum4a_witness` (`Errata.lean`): on $\mathbf{a} = (-1, -1, -1)$ and
    $\mathbf{B} = \begin{bmatrix} 4 & -1 & -1 \\ -1 & 4 & -1 \\ -1 & -1 & 4 \end{bmatrix}$
    (realizing `obligateMutualism3` with $\det(\mathbf{B}) = 50 > 0$),
    $p_{156} = -15 < 0$, $p_{246} = 15 > 0$, and $p_{345} = -15 < 0$.
  - `erratum4a_repaired_signs` (`Errata.lean`): proves universally that every
    $(\mathbf{a}, \mathbf{B})$ realizing `obligateMutualism3` with $\det(\mathbf{B}) > 0$ has
    $p_{156} < 0$, $p_{246} > 0$, and $p_{345} < 0$.
  - `obligateMutualism3RefutationTree` and `no_validSignCompletion_obligateMutualism3`
    (`Impossibility.lean`) verify the corrected Grassmann–Plücker refutation.

### 4b. Index Misprint $b_{11} b_{22}$ in the Second Feasibility Identity (L628)

- **Compiled source statement (`main_update.tex` L628)**:
  $$a_1(b_{23}b_{31} - b_{21}b_{33}) + a_2(-b_{13}b_{31} + b_{11}b_{33}) +
    a_3(b_{13}b_{21} - b_{11}b_{22}) = -p_{146} - p_{246} - p_{346} > 0.$$
- **Discrepancy**: Since $-p_{346} = -a_3 B_{32} = -a_3(b_{11}b_{23} - b_{13}b_{21}) =
  a_3(b_{13}b_{21} - b_{11}b_{23})$, the final product in the $a_3$-coefficient is $b_{11} b_{23}$
  rather than $b_{11} b_{22}$.
- **Repaired formalization and counterexample**: `example3_5_feasibility_identities`
  (`Impossibility.lean`) proves the three corrected feasibility identities;
  `erratum4b_feasibility2_literal_mismatch` (`Errata.lean`) verifies that on
  `(erratum4A, erratum4B)` the literal left-hand side evaluates to $-5$ whereas
  $-p_{146} - p_{246} - p_{346} = -25$.

---

### 5. Inner-Column Region Counts in Table 1 (`table:2by 2`, `main_update.tex` L1147–1165)

- **Compiled source statement (`main_update.tex` L1129–1165)**: For $n = 2$ with
  $b_{11} = b_{22} = 1$, Section 6 defines the four feasibility/stability polynomials
  $F_1 = a_1 - a_2 b_{12}$, $F_2 = a_2 - a_1 b_{21}$,
  $T = F_1 + F_2 = a_1 + a_2 - a_1 b_{21} - a_2 b_{12}$, and $D = 1 - b_{12} b_{21}$ (L1129),
  states that the arrangement in $\mathbb{R}^4$ with $a_i, b_{ij} \neq 0$ has $72$ contractible
  regions in total (`8` with $(F, S)$, `2` in $[-,-,-,-]$, `32` non-$(F, S)$ regions on realizable
  sign patterns, and `(1, 0, 2, 7)` out of `10` in $[+,+,+,+]$), and tabulates per-pattern
  counts `(F, S), (F, not S), (S, not F), (not F, not S)` in Table 1.
- **Discrepancy**: Machine-checked exact counting (`card_connectedComponents_arrangement2`,
  `card_connectedComponents_arrangement2_feasibleStable`,
  `card_connectedComponents_arrangement2_allNeg`,
  `card_connectedComponents_arrangement2_realizablePat_fail`, and `table1_exact_counts2` in
  `HypersurfaceRegions2.lean`) confirms every row total (`10, 2, 3, 3, 8, 2, 4, 3, 10, 3`, weighted
  sum `72`) and every headline count (`8`, `2`, `32`, and `[+,+,+,+]` `(1, 0, 2, 7)`), as well as
  rows `[+,+,-,-]`, `[+,-,-,-]`/`[-,+,-,-]`, `[-,-,-,-]`, and `[+,-,+,+]`/`[-,+,+,+]`, but reveals
  inner-column miscounts in five rows of Table 1 under $F = (F_1 > 0 \land F_2 > 0)$ and
  $S = (T > 0 \land D > 0)$:
  1. `[-,-,+,-]` / `[-,-,-,+]` (L1165) prints `(0, 1, 1, 1)` whereas $F$ is algebraically empty
     everywhere in these quadrants ($F_2 = b_{11}a_2 - a_1 b_{21} < 0$ for `[-,-,+,-]`, and
     $F_1 = b_{22}a_1 - a_2 b_{12} < 0$ for `[-,-,-,+]`); the true counts are `(0, 0, 1, 2)`.
  2. `[+,+,+,-]` / `[+,+,-,+]` (L1151) prints `(1, 0, 0, 2)` instead of `(1, 0, 1, 1)`.
  3. `[+,-,+,-]` / `[-,+,-,+]` (L1153) prints `(1, 0, 0, 2)` instead of `(1, 0, 1, 1)`.
  4. `[+,-,-,+]` / `[-,+,+,-]` (L1161) prints `(0, 0, 0, 3)` instead of `(0, 0, 1, 2)`.
  5. `[-,-,+,+]` (L1163) prints `(0, 1, 1, 8)` instead of `(0, 1, 2, 7)`.
- **Repaired formalization and counterexamples**: `table1_exact_counts2` (`HypersurfaceRegions2.lean`)
  certifies all 16 exact `(F∧S, F∧¬S, ¬F∧S, ¬F∧¬S)` 4-tuples. In `Errata.lean`:
  - `erratum5_mmpm_never_feasible`, `erratum5_mmmp_never_feasible`, and
    `erratum5_mmpm_arrangement2_no_feasible` prove universally that no parameter pair in
    `[-,-,+,-]` or `[-,-,-,+]` is feasible (for either `adjSteadyState` or `steadyState`).
  - `erratum5_pppm_notF_S_witness`, `erratum5_pmpm_notF_S_witness`,
    `erratum5_pmmp_notF_S_witness`, `erratum5_mmpm_notF_S_witness`, and
    `erratum5_mmpp_two_notF_S_witnesses` exhibit explicit points in `Arrangement2` witnessing all
    corrected `(¬F ∧ S)` regions (including two distinct connected components in `[-,-,+,+]`).
