# Unconditional Pseudorandomness against Shallow Quantum Circuits (`arXiv:2507.18796`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **Soumik Ghosh, Sathyawageeswar Subramanian, and Wei Zhan**, *Unconditional Pseudorandomness against Shallow Quantum Circuits* (`arXiv:2507.18796`), proving every definition, lemma, corollary, and theorem unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Unconditional Pseudorandomness against Shallow Quantum Circuits*
- **Author(s)**: Soumik Ghosh, Sathyawageeswar Subramanian, Wei Zhan
- **Copyright**: Copyright © 2025 Soumik Ghosh, Sathyawageeswar Subramanian, Wei Zhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18796 (`arXiv:2507.18796v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse (`Mathlib`, `Cslib`, `CslibFrontier`)

This formalization builds directly on canonical upstream definitions and theorems:

- **Quantum circuits, density matrices, POVMs, and trace distance**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.traceDistance`, `Cslib.Quantum.POVM.basis.measureDensity`, and `Matrix.traceNorm` (`CslibFrontier.Computability.Circuit.Quantum.Basic`, `CslibFrontier.Foundations.Quantum.{Bipartite,DensityMatrix,POVM.Density}`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`).
- **Boolean circuits, decision trees, Fourier analysis, and fooling**: `Cslib.BitString`, `Cslib.Circuits.Circuit`, `Cslib.Circuits.Boolean.Unbounded`, `Cslib.Circuits.Boolean.Braverman.exists_lowDegree_approx`, `Cslib.DecisionTree.Shallow`, `Cslib.BitString.Fools`, `Cslib.BitString.IsKWiseIndependent`, `Cslib.Crypto.Negligible`, `Cslib.PolynomiallyBounded`, and `Cslib.Probability.PMF` (`Cslib.Crypto.Negligible`, `Cslib.Probability.PMF`, `CslibFrontier.Computability.Circuit.Boolean.{Unbounded,Hastad,LMN,Braverman.Approximation}`, `CslibFrontier.Computability.DecisionTree.{Restrict,Switching,Fourier}`, `CslibFrontier.Probability.{Fooling,Fooling.OneSided,SmallBias.AlmostIndependent,StatisticalDistance}`).
- **Haar measure and complex linear algebra**: Mathlib's `MeasureTheory.Measure.haar`, `Matrix.unitaryGroup`, `Matrix.IsHermitian.eigenvalues`, `CFC.sqrt`, and Bochner integration.

## Module Architecture

All 22 submodules live in `namespace Papers.arxiv_2507_18796` and are re-exported by `Papers/arxiv_2507_18796.lean`:

| Module | Role |
| :--- | :--- |
| `QuantumDefs.lean` | Matrix Frobenius/trace norms, von Neumann entropy, arbitrary-subset partial trace `reducedState`, tensor powers, `eq:tr_frob` |
| `DesignsAndCircuits.lean` | Haar unitary/state measures, `StateEnsemble`, `UnitaryEnsemble`, exact/approx `t`-designs, `lma:statedesign`, `lma:approxdesign`, `LayeredQNC`, `HybridCircuit`, `IsPRS`, `DemonstratesPseudoentanglement`, `IsParallelQueryPRU`, `IsTCopyPRG`, `IsPRG` |
| `Schmidt.lean` | Tensor-product & Schmidt decompositions, `schmidtRank`, `schmidt rank` lemma, entropy-rank bound |
| `RecursiveSchmidt.lean` | 1D-local `QNC` Schmidt rank bound (`lma:SD`) and Recursive Schmidt Decomposition (`lma:RSD`) |
| `ComplexGaussian.lean` | Symmetric subspace projector `symProj`, complex Gaussian Wick formula, `U |0^n⟩` transitivity |
| `HaarMoments.lean` | Exact Haar `t`-th moment (`symProj`), Page's purity bound (`lma:page`), orthogonal purity bound (`lma:page_orth`) |
| `PageConcentration.lean` | `t`-copy reduced-state concentration for Haar states (`col:page_haar`) and approximate 2-designs (`col:page_design`) |
| `SubspaceDefs.lean` | Random phased subspace states (`def:subspaces`), entropy upper bound `≤ d`, linear-independence combinatorics |
| `Lightcone.lean` | Backward/forward lightcones of `LayeredQNC`, trace-norm contraction, and `eq:ac0` marginal factorization |
| `SubspaceDesign.lean` | Appendix A (`eq:append`) proof that `d`-dim random phased subspace states with `2t`-wise independent phases are approximate state `t`-designs (`thm:qnc0cte` design half) |
| `QNCPRS.lean` | Unconditional PRS from approximate 2-designs against single-output (`thm:prs`) and multi-output (`thm:qnc_multiout`) `QNC` |
| `SubspaceSeparation.lean` | Computational-basis `(d + 1)`-copy lower bound `1 - O(2^d / 2^n)` (`thm:qnc0cte` separation half) |
| `PRUDecomp.lean` | Parallel-query state `eq:pru2` decomposition along `RecursiveSchmidtDecomp` and Frobenius norm contraction |
| `PRUConcentration.lean` | Parallel-query reduced-state concentration for Haar unitaries (`col:pru_haar`) and approximate unitary 2-designs (`col:pru_design`) |
| `PRU.lean` | Unconditional parallel-query PRUs from approximate unitary 2-designs against 1D-local `QNC` (`thm:qncpru`) |
| `MultiSwitchingBlock.lean` | Common partial decision trees and invertible full-term multi-DNF block encoding/counting |
| `MultiSwitching.lean` | Håstad's multi-switching lemma via tree-walk encoding and tight Fourier tail bounds for AC⁰ circuit families |
| `AC0Fooling.lean` | Two-distribution Fourier smoothing, Harsha–Srinivasan error-tolerant majority polynomial, `lma:fool2`, and `lma:fool` |
| `AC0QNC.lean` | Unconditional PRS against `AC⁰ ∘ QNC⁰`: no ancilla (`thm:acqnc`), `polylog(n)` ancillae (`thm:acqnc2`), and sublinear ancillae for exact 2-designs (`col:acqnc`) |
| `Pseudoentanglement.lean` | Rényi-2 entropy lower bound, explicit `4`-wise independent phase distribution, `col:pre`, and `DemonstratesPseudoentanglement` instantiation |
| `AC0PRU.lean` | Unconditional parallel-query PRUs from approximate unitary 2-designs against `AC⁰ ∘ QNC⁰` (`thm:acqncpru`) |
| `Witnesses.lean` | Unconditional non-degenerate intended-domain joint non-vacuity witnesses (`n ≥ 2`, `√n` vs `n / 2 - 2` pseudoentanglement, nontrivial circuits and ensembles) |

## Paper-to-Lean Correspondence

Every compiled definition, lemma, corollary, and theorem in `main.tex` maps 1-to-1 to declarations in `namespace Papers.arxiv_2507_18796`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Def. PRS (L371) | `IsPRS`, `isPRS_iff` | `DesignsAndCircuits.lean` |
| §2 Def. Pseudoentanglement (L378) | `DemonstratesPseudoentanglement`, `demonstratesPseudoentanglement_iff` | `DesignsAndCircuits.lean` |
| §2 Def. `QNC` & hybrid `AC ∘ QNC` (L384) | `QGateLayer`, `LayeredQNC`, `HybridCircuit` | `DesignsAndCircuits.lean` |
| §2 Def. `def:PRU` (L390) | `ParallelOracleDistinguisher`, `IsParallelQueryPRU` | `DesignsAndCircuits.lean` |
| §2 Def. `t`-copy PRG / PRG (L402) | `IsTCopyPRG`, `IsPRG` | `DesignsAndCircuits.lean` |
| §2 Def. State `t`-design (L410) | `IsExactStateDesign`, `IsApproxStateDesign` | `DesignsAndCircuits.lean` |
| §2 Lemma `lma:statedesign` (L416) | `expect_frobNormSq_reducedState_le_of_approxStateDesign` | `DesignsAndCircuits.lean` |
| §2 Def. `definition_tdesign` (L436) | `IsExactUnitaryDesign`, `IsApproxUnitaryDesign` | `DesignsAndCircuits.lean` |
| §2 Lemma `lma:approxdesign` (L448) | `expect_frobNormSq_reducedState_ketBra_le_of_approxUnitaryDesign` | `DesignsAndCircuits.lean` |
| §2 Def. Tensor-product decomp. (L468) | `IsTensorProductDecomp`, `schmidtRank` | `Schmidt.lean` |
| §2 Lemma `schmidt rank` (L476) | `exists_schmidtDecomp`, `isSchmidtDecomp_card_eq`, `schmidtRank_le_of_isTensorProductDecomp` | `Schmidt.lean` |
| §3 Lemma `lma:page` (L491) | `expected_frobNormSq_sub_maxMixed_haar_le` | `HaarMoments.lean` |
| §3 Corollary `col:page_haar` (L496) | `expected_traceNorm_sub_maxMixed_haar_le`, `measure_bad_reducedState_haar_le` | `PageConcentration.lean` |
| §3 Corollary `col:page_design` (L523) | `expected_traceNorm_sub_maxMixed_design_le`, `prob_bad_reducedState_design_le` | `PageConcentration.lean` |
| §3 Theorem `thm:prs` (L539) | `isPRS_of_approxStateDesign_qnc_singleOut` | `QNCPRS.lean` |
| §3 Corollary `thm:qnc_multiout` (L558) | `isPRS_of_approxStateDesign_qnc_multiOut` | `QNCPRS.lean` |
| §3.1 Def. `def:subspaces` (L573) | `SubspaceDim`, `phasedSubspaceState`, `phasedSubspaceEnsemble`, `vonNeumannEntropy_phasedSubspaceState_le` | `SubspaceDefs.lean`, `SubspaceDesign.lean` |
| §3.1 Theorem `thm:qnc0cte` & App. A (L578, L881) | `isApproxStateDesign_phasedSubspace`, `tvDist_compBasis_phasedSubspace_haar_ge` | `SubspaceDesign.lean`, `SubspaceSeparation.lean` |
| §3.2 Lemma `lma:fool` (L589) | `ac0_fools_almostKWiseIndependent` | `AC0Fooling.lean` |
| §3.2 Theorem `thm:acqnc` (L593) | `isPRS_of_approxStateDesign_ac0_qnc_noAncilla` | `AC0QNC.lean` |
| §3.2 Lemma `lma:fool2` (L608) | `ac0_fools_almostKWiseIndistinguishable_of_minEntropy` | `AC0Fooling.lean` |
| §3.2 Theorem `thm:acqnc2` (L630) | `isPRS_of_approxStateDesign_ac0_qnc_polylogAncilla` | `AC0QNC.lean` |
| §3.2 Corollary `col:acqnc` (L660) | `isPRS_of_exactStateDesign_ac0_qnc_sublinearAncilla` | `AC0QNC.lean` |
| §3.2 Corollary `col:pre` (L670) | `corollary_pre_phasedSubspace_4wise`, `demonstratesPseudoentanglement_phasedSubspace_4wise` | `Pseudoentanglement.lean` |
| §4 Lemma `lma:SD` (L704) | `schmidtRank_local1D_le` | `RecursiveSchmidt.lean` |
| §4 Lemma `lma:RSD` (L714) | `exists_recursiveSchmidtDecomp` | `RecursiveSchmidt.lean` |
| §4 Lemma `lma:page_orth` (L737) | `expected_frobNormSq_reducedState_orth_haar` | `HaarMoments.lean` |
| §4 Corollary `col:pru_haar` (L766) | `expected_traceNorm_reducedState_pru_haar_le`, `measure_bad_reducedState_pru_haar_le` | `PRUConcentration.lean` |
| §4 Corollary `col:pru_design` (L822) | `expected_traceNorm_reducedState_pru_design_le`, `prob_bad_reducedState_pru_design_le` | `PRUConcentration.lean` |
| §4 Theorem `thm:qncpru` (L829) | `isParallelQueryPRU_of_approxUnitaryDesign_local1D_qnc` | `PRU.lean` |
| §4 Theorem `thm:acqncpru` (L840) | `isParallelQueryPRU_of_approxUnitaryDesign_ac0_qnc` | `AC0PRU.lean` |
