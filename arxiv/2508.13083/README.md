# Congested Clique Counting for Local Gibbs Distributions (`arXiv:2508.13083`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Joshua Z. Sobel, *Congested Clique Counting for Local Gibbs Distributions* (`arXiv:2508.13083`).

Every compiled definition, algorithm, theorem, and corollary in `main.tex`—together with unconditional non-degenerate joint-hypothesis witnesses on concrete finite graphs—is formalized and proved in `namespace Papers.arxiv_2508_13083` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Congested Clique Counting for Local Gibbs Distributions*
- **Author(s)**: Joshua Z. Sobel
- **Copyright**: \Copyright{Joshua Z. Sobel}
- **Source**: https://arxiv.org/abs/2508.13083 (`arXiv:2508.13083v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations are exported through [Papers/arxiv_2508_13083.lean](Papers/arxiv_2508_13083/) in `namespace Papers.arxiv_2508_13083`:

- `Papers/arxiv_2508_13083/GibbsDefs.lean`: Gibbs distributions (`GibbsModel`, `GibbsModel.gibbsPMF`), partition functions (`GibbsModel.partitionFunction`, `GibbsModel.partitionFunctionInfty`), pairwise Markov random fields (`PairwiseMRF`, `PairwiseMRF.RepresentsGibbs`), and specializations to the Potts (`pottsModel`, `pottsMRF`) and hardcore (`hardcoreModel`, `hardcoreMRF`) models.
- `Papers/arxiv_2508_13083/CongestedClique.lean`: Synchronous Congested Clique deterministic (`CCProtocol`) and randomized (`RandCCProtocol`) protocol models, composition combinators, gathering primitives (`gatherAtZero`, `gatherMatrixAtZero`), and 3D subcube two-hop distribution and aggregation (`twoHopDistribute`, `twoHopAggregate`).
- `Papers/arxiv_2508_13083/DistributedMH.lean`: Algorithm 1 (Distributed Metropolis-Hastings, `distributedMH`), reversibility and stationarity (`isReversible_distributedMH`, `isStationary_distributedMH`), and explicit hardcore (`hardcoreMH`) and Potts (`pottsMH`) specializations.
- `Papers/arxiv_2508_13083/ParallelAnnealing.lean`: Theorem 3 (`simulatedAnnealingTheorem`), approximate-sampling perturbation stability (`simulatedAnnealingTheorem_approx`), and the large-`β` ground-state partition function bridge (`approx_partitionFunctionInfty_of_large_beta`), proved from first principles using Chebyshev variance bounds for the paired-product estimator over a deterministic adaptive-ratio cooling schedule.
- `Papers/arxiv_2508_13083/HardcoreMixing.lean`: `O(log (n / δ))` path-coupling mixing time bound for the hardcore Distributed Metropolis-Hastings chain when `λ ≤ α / (Δ - 1)` for `α < 1` and `Δ ≥ 2` (`hardcoreMixing`, `hardcoreMixing_gibbs`).
- `Papers/arxiv_2508_13083/PottsMixing.lean`: `O(log (n / δ))` path-coupling mixing time bound for the antiferromagnetic Potts Distributed Metropolis-Hastings chain at all `β ≥ 0` when `q ≥ α Δ` for `α > 2` (`pottsMixing`, `pottsMixing_gibbs`, formalizing Section 3.1 and Appendix A).
- `Papers/arxiv_2508_13083/Simulation.lean`: Theorem 1 (`simulationTheorem`), simulating `n` independent Distributed Metropolis-Hastings chains in parallel in `O(n^{1/3})` Congested Clique rounds with `O(log n)`-bit messages via 3D subcube two-hop aggregation.
- `Papers/arxiv_2508_13083/LocalGibbs.lean`: Local Gibbs distributions (`LocalGibbsSpec`), `O(n^{1/3})`-round distributed Hamiltonian aggregation (`aggregateHamiltonians`), and Potts (`pottsLocalGibbs`) and hardcore (`hardcoreLocalGibbs`) instances.
- `Papers/arxiv_2508_13083/BatchCollect.lean`: Batched sequential protocol collection (`seqCollect`), annealing sample indexing (`extractWV`, `pi_map_extractWV`), and auxiliary graph/energy utilities.
- `Papers/arxiv_2508_13083/CountingCorollaries.lean`: Corollary 1 (`localGibbsCounting`, `Õ(n^{1/3} / ε²)` rounds for general local Gibbs distributions) and Corollary 2 (`colorcount`, `Õ(n^{1/3} / ε²)` rounds for `q`-coloring counting when `q > α Δ`, `α > 2`).
- `Papers/arxiv_2508_13083/HardcoreRouting.lean`: Explicit two-hop Valiant-style routing protocol (`hardcoreFastBatchProt`) for `n` parallel hardcore chains and exactness on the low-load routing event (`hardcoreFastBatchEval_exact_on_goodRouting`).
- `Papers/arxiv_2508_13083/HardcoreFast.lean`: Hardcore Fast `n`-Sampling Theorem (`hardcoreFastNSampling`), drawing `n` approximate hardcore samples in `Θ̃(1)` rounds with failure probability at most `1 / n²` via Chernoff and union bounds on active-proposal loads.
- `Papers/arxiv_2508_13083/HardcoreCounting.lean`: Corollary 3 (`hardcorecounting`), approximating the hardcore partition function within multiplicative error `ε` with probability at least `3 / 4` in `Õ(1 / ε²)` rounds when `λ ≤ α / (Δ - 1)` for `α < 1`.
- `Papers/arxiv_2508_13083/LowerBound.lean`: Conditional triangle-detection lower bound (`lowerBound`, `lowerBound_of_known_Z0`) and `O(log (n / δ))` mixing proof for the triangle Gibbs model (`triangleMH_mixing`) when `ε ≤ 1 / (32 n²)`.
- `Papers/arxiv_2508_13083/Witnesses.lean`: Unconditional non-degenerate joint-hypothesis witnesses on 3-vertex graphs (`K₃` and `P₃`) for all 9 headline theorems.

## Upstream Library Reuse

The formalization builds directly on canonical objects and theorems from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Cslib.Probability.MarkovChain`: `Cslib.MarkovChain`, `IsReversible`, `IsStationary`, `pow_succ_apply`, `one_apply`.
- `Cslib.Probability.PMF`: `PMF.pi`, `PMF.pi_apply`, `PMF.pi_bind`, `PMF.pi_map`, `PMF.sum_pi_mul_eval`, `PMF.sum_pi_mul_sum`, `PMF.sum_pi_mul_sum_sq`, `PMF.sum_pi_mul_prod`, `PMF.uniformOfFintype`.
- `CslibFrontier.Probability.Chernoff`: `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`.
- `CslibFrontier.Probability.StatisticalDistance.{TotalVariation,Coupling,Product}`: `CoupledWithin` (`.map`, `.map₂`, `.dist_le`, `.toOuterMeasure_le`), `closeTo_of_dist_le_ofReal`, `dist_pi_le_sum`.
- `CslibFrontier.Probability.MarkovChain.{MixingTime,PathCoupling}`: `mixingTime`, `distToStationary`, `IsStationary.mixingTime_le_of_pathCoupling`, `IsStationary.dist_le_of_pathCoupling_on`, `IsStationary.mixingTime_le_ceil_logb_mul`, `IsStationary.mixingTime_le_iff`, `isPathMetric_hammingDist`.
- `CslibFrontier.Combinatorics.SimpleGraph.{HardCore,Coloring}`: `SimpleGraph.hardCorePartition`, `SimpleGraph.hardCorePMF`, `SimpleGraph.properColorings`, `SimpleGraph.IsProperColoring`.
- `CslibFrontier.Probability.PMF.Event`: `toOuterMeasure_ne_top`, `toOuterMeasure_toReal_add_compl`.

## Source-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2508.13083`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2508_13083` | Non-degenerate witness |
| :--- | :--- | :--- |
| §2.1 Congested Clique (L106) | `CCProtocol`, `RandCCProtocol` (`CongestedClique.lean`) | `witness_simulationTheorem` |
| §2.2 Def. 1 Gibbs Distribution (L111) | `GibbsModel`, `GibbsModel.gibbsPMF` (`GibbsDefs.lean`) | `witness_simulatedAnnealingTheorem` |
| §2.2 Def. 2 Partition Function (L117) | `GibbsModel.partitionFunction`, `GibbsModel.partitionFunctionInfty` (`GibbsDefs.lean`) | `witness_simulatedAnnealingTheorem` |
| §2.2 Potts & Hardcore Models (L125–136) | `pottsModel`, `hardcoreModel`, `SimpleGraph.hardCorePartition`, `SimpleGraph.properColorings` (`GibbsDefs.lean`) | `witness_colorcount`, `witness_hardcorecounting` |
| §2.4 Theorem 3 Parallel Simulated Annealing (L151–153) | `simulatedAnnealingTheorem`, `simulatedAnnealingTheorem_approx` (`ParallelAnnealing.lean`) | `witness_simulatedAnnealingTheorem` |
| §2.5 Pairwise MRF (L158–178) | `PairwiseMRF`, `PairwiseMRF.RepresentsGibbs`, `pottsMRF`, `hardcoreMRF` (`GibbsDefs.lean`) | `witness_localGibbsCounting` |
| §2.5 Local Gibbs Distribution (L181–189) | `LocalGibbsSpec`, `pottsLocalGibbs`, `hardcoreLocalGibbs` (`LocalGibbs.lean`) | `witness_localGibbsCounting` |
| §2.6 Algorithm 1 Distributed Metropolis-Hastings (L194–207) | `distributedMH`, `isReversible_distributedMH`, `isStationary_distributedMH` (`DistributedMH.lean`) | `witness_hardcoreMixing`, `witness_pottsMixing` |
| §3.1 Hardcore Fast Mixing Theorem (L213–215) | `hardcoreMixing`, `hardcoreMixing_gibbs` (`HardcoreMixing.lean`) | `witness_hardcoreMixing` |
| §3.1 & App. A Potts Fast Mixing Theorem (L226–227, L297) | `pottsMixing`, `pottsMixing_gibbs` (`PottsMixing.lean`) | `witness_pottsMixing` |
| §1.1 & §3.2 Theorem 1 Parallel `n`-Chain Simulation (L80–81, L233) | `simulationTheorem`, `simulateNChainsStep_runPMF`, `simulateNChainsSteps_runPMF` (`Simulation.lean`) | `witness_simulationTheorem` |
| §3.2 Corollary 1 General Local Gibbs Counting (L251–252) | `localGibbsCounting`, `aggregateHamiltonians` (`CountingCorollaries.lean`, `LocalGibbs.lean`) | `witness_localGibbsCounting` |
| §1.1 & §3.2 Corollary 2 `q`-Coloring Counting (L85–87, L260) | `colorcount` (`CountingCorollaries.lean`) | `witness_colorcount` |
| §3.2 Hardcore Fast `n`-Sampling Theorem (L263–264) | `hardcoreFastNSampling` (`HardcoreFast.lean`) | `witness_hardcoreFastNSampling` |
| §1.1 & §3.2 Corollary 3 Hardcore Counting (L91–93, L275) | `hardcorecounting` (`HardcoreCounting.lean`) | `witness_hardcorecounting` |
| §1.1 & §3.3 Conditional Lower Bound (L98–99, L280–287) | `lowerBound`, `lowerBound_of_known_Z0`, `triangleMH_mixing` (`LowerBound.lean`) | `witness_lowerBound` |

## Building & Verification

```bash
lake build
lake exe module-system Papers.arxiv_2508_13083
lake exe axioms --module Papers.arxiv_2508_13083
lake exe runLinter --no-build
```
