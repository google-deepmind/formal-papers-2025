# Formalization of `arXiv:2508.09143v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This formalization targets `arXiv:2508.09143v3` (`2026_jogo.tex`) and follows its compiled statement numbering (Definitions 1–3, Lemma 1, Proposition 2, Lemma 3, Lemma 4, Proposition 5, Proposition 6, Corollary 7, Proposition 8, Lemma 9, and Proposition 10). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Non-empty family guard in Lemma 4 (`Papers/arxiv_2508_09143/AngularIntervals.lean`)**: The image-of-intersection equalities `InjOn.image_iInter_fin` and `image_iInter_fin_of_injective` include the explicit hypothesis `0 < N` corresponding to the non-empty index range `ℓ = 1, ..., N` in the paper (for `N = 0`, the empty intersection is the whole domain and equality with the ambient codomain requires surjectivity).
- **Boundary-sharpness witnesses (`AngularIntervals.lean`, `TorsionIntersection.lean`)**: The formalization includes constructive 3D and real-analytic witnesses verifying the sharpness of the stated boundary conditions in `2026_jogo.tex`:
  - `lemma1_tauMinus_unrepaired_counterexample` confirms that the reversed endpoint order `τ⁻(dHi) ≤ t ≤ τ⁻(dLo)` in Lemma 1 is necessary whenever `dLo < dHi`.
  - `floorWrapAdd_half_pi_not_mem_Ioc` confirms that a naive floor-modulo formula maps `π / 2 + π / 2` to `-π ∉ (-π, π]`, motivating the canonical `(-π, π]` representative used in `angleWrapAdd` (Section 3).
  - `corollary1_unrepaired_wrap_counterexample` confirms that the two-interval split in Corollary 7 is necessary whenever a shifted interval crosses the `-π / π` cut (`ωLo > ωHi`).
  - `lemma4_coplanar_trans_counterexample` confirms that the hypothesis `φ_{u,v,w,z} ∉ {0, π}` in Lemma 9 is necessary at coplanar *trans* quadruples (`φ = π`).
- **Section 5 `RMSD` optimization domain (`SolutionMetrics.lean`)**: `rmsd` minimizes over the special orthogonal group `SO(3)` (`specialOrthogonalGroup3`, i.e., `3 × 3` orthogonal matrices with determinant `1`), matching the chirality-preserving definition in Section 5 of `2026_jogo.tex`.

## Source & Attribution

- **Title**: *An Angle-Based Algorithmic Framework for the Interval Discretizable Distance Geometry Problem*
- **Author(s)**: Wagner da Rocha, Carlile Lavor, Leo Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin
- **Copyright**: Copyright © 2026 Wagner da Rocha, Carlile Lavor, Leo Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09143 (`arXiv:2508.09143v3`); arXiv q-bio.BM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the compiled mathematical definitions, geometric constructions, lemmas, propositions, corollaries, algorithmic soundness and completeness results, protein backbone `hc` ordering theory, and metric definitions from Sections 1–5 of `arXiv:2508.09143v3` (`2026_jogo.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2508_09143`.

Empirical C implementation benchmarks, runtime logs, and experimental statistics on the PDB structures in Section 5 (beyond exact edge/vertex count identities and solution metrics) are computational experiments outside the deductive theorem inventory.

## Module Map

- [Papers/arxiv_2508_09143/](Papers/arxiv_2508_09143/): Lean 4 module directory containing all nine paper leaves.
- [Defs.lean](Papers/arxiv_2508_09143/Defs.lean): Definitions 1–3 (`IDGPInstance`, `IsRealization`, `IsExactDGP`, `dgpGlobalObjective`, `exactEdges`, `intervalEdges`, `StrictTriangleInequalities`, `IsExactTriangleClique`, `IsIDDGPOrder`, `three_le_adjPredCount`).
- [TorsionFrame.lean](Papers/arxiv_2508_09143/TorsionFrame.lean): 3D Euclidean frame primitives (`sphericalShell`, `eucCross`, `axialProj`, `radialDist`, `torsionParamP`, `torsionParamQ`, `torsionCosFromDist`, `frameAxisE`, `frameNormalZ`, `frameInPlaneY`, `torsionCirclePoint`, `tauPlus`, `tauMinus`, `torsionIntervalSet`, `torsionAngle`, `angleWrapAdd`, `angleShiftSet`).
- [FrameGeometry.lean](Papers/arxiv_2508_09143/FrameGeometry.lean): cross-product identities `(P1)–(P7)`, orthonormal right-handed frame identities, Heron characterization of `radialDist > 0`, `0 < 2 * q ≤ p`, sphere-distance identities, and torsion-angle inversion.
- [AngularIntervals.lean](Papers/arxiv_2508_09143/AngularIntervals.lean): Lemma 1 (bijectivity, interval images, and endpoint-order sharpness witness), Proposition 2, Lemma 3, Lemma 4, Proposition 5, and orthogonal plane-reflection symmetry (`planeReflect`).
- [TorsionIntersection.lean](Papers/arxiv_2508_09143/TorsionIntersection.lean): `angleWrapAdd` vs `floorWrapAdd` cut analysis, Proposition 6, Corollary 7 (non-wrapping vs wrapping dichotomy and wrap-around sharpness witness), Proposition 8 (`multiShellAngularSet`), and Lemma 9 (torsion-angle sign formula and coplanar *trans* boundary witness).
- [SolutionCardinality.lean](Papers/arxiv_2508_09143/SolutionCardinality.lean): `multiShellSolutionSet` bijection with `multiShellAngularSet ⊆ (-π, π]` (`bijOn_multiShellAngularSet`), empty/finite/countable/discrete characterizations, singleton finiteness (`≤ 2` solutions), and step candidate sets (`ibpRawSample`, `ibpFilteredSample`, `iabpSample`, `itbpAngularSet`, `itbpSample`).
- [AlgorithmicFramework.lean](Papers/arxiv_2508_09143/AlgorithmicFramework.lean): predecessor reference triple extraction (`IsValidRefTriple`, `IsIDDGPOrder.exists_validRefTriple`), recursive `ibpSearch`, `iabpSearch`, and `itbpSearch` algorithms (Algorithms 1–2) with end-to-end realization soundness and non-degenerate completeness.
- [ProteinOrder.lean](Papers/arxiv_2508_09143/ProteinOrder.lean): Section 4 protein chain modeling (`ResidueKind`, `ProteinAtom`, `hcOrderEquiv`, `card_proteinAtom`, `backbonePhi`/`Psi`/`Omega`), law-of-cosines triangle lemma, exact edge count `14 * nRes + 1`, Proposition 10 (`hcOrder_isIDDGPOrder`), `1/4` search-tree reduction, and Section 4.3 PDB interval/van der Waals/distance-from-torsion definitions.
- [SolutionMetrics.lean](Papers/arxiv_2508_09143/SolutionMetrics.lean): explicit non-coplanar 12-atom (`nRes = 2`) protein witness (`twoResidueCoords`, `twoResidueInstance`) jointly satisfying `IsProteinIDGPInstance`, `hcOrder_isIDDGPOrder`, `IsRealization`, and end-to-end `iabpSearch` execution, together with Section 5 `MDE`, `LDE`, and `RMSD` (`SO(3)` minimization via `specialOrthogonalGroup3`, proper-rotation invariance, simultaneous `O(3)` invariance, symmetry, and compactness attainment `rmsd_attained`).
