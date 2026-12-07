# Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pascal O. Vontobel, *Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers* (`arXiv:2509.19910v1`).

## Source & Attribution

- **Title**: *Understanding the ratio of the partition sum to its Bethe approximation via double covers*
- **Author(s)**: Pascal O. Vontobel
- **Copyright**: Copyright © 2025 Pascal O. Vontobel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19910 (`arXiv:2509.19910v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, propositions, theorems, and examples in this formalization are proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero conditional open-conjecture hypotheses:

- **Normal factor graphs, finite graph covers, and Bethe partition sums (Sections I–III)**:
  Defines finite normal factor graphs (`NormalFactorGraph`) with half (external) edges, full (internal) edges, and local potentials; global functions and partition sums $Z(\mathcal{N})$ (Eq. 1); $M$-covers $\mathcal{N}^{(\pi)}$ via edge permutations $\pi \in S_M^{E_{\mathrm{full}}}$; degree-$M$ Bethe partition sums $Z_{\mathrm{B}, M}(\mathcal{N})$ (Eq. 3) and the combinatorial Bethe partition sum $Z_{\mathrm{B}}(\mathcal{N}) = \limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N})$ (Eq. 2); the base identity $Z_{\mathrm{B}, 1}(\mathcal{N}) = Z(\mathcal{N})$ (Eq. 4); stationary sum-product algorithm (SPA) messages and the analytical Bethe partition sum; the ratio $\rho(\mathcal{N}) = Z(\mathcal{N}) Z_{\mathrm{B}}(\mathcal{N}) / Z_{\mathrm{B}, 2}(\mathcal{N})^2$ (Eq. 7); finite telescoping ratio products and dyadic scaling limits (Eq. 10 and Section III); and Examples 1–2 (Figures 2 and 3a–3b).
- **Single-cycle graphical model analysis (Section IV & Appendix A)**:
  Constructs the binary single-cycle normal factor graph with strictly positive $2 \times 2$ transfer matrix $\mathbf{T}_{f_1}$ (Figure 4), establishes the Perron-Frobenius spectral gap $\lambda_1 > |\lambda_2|$, proves exact closed-form formulas for $Z(\mathcal{N}) = \lambda_1 + \lambda_2$, $Z_{\mathrm{B}, 2}(\mathcal{N}) = \sqrt{\lambda_1^2 + \lambda_1 \lambda_2 + \lambda_2^2}$, and both analytical (SPA) and combinatorial ($\limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N})$) Bethe partition sums $Z_{\mathrm{B}}(\mathcal{N}) = \lambda_1$ (Proposition 1 and Appendix A), derives $\rho(\mathcal{N}) = 1 - \xi^2 / (1 + \xi + \xi^2)$ and its fourth-order expansion $1 - \xi^2 + \xi^3 + O(\xi^4)$, and specializes to the log-supermodular Ising transfer matrix $\mathbf{T}_{f_1} = \bigl(\begin{smallmatrix} 1 & \theta \\ \theta & 1 \end{smallmatrix}\bigr)$ ($0 < \theta \le 1$) showing $\rho(\mathcal{N}) = 2(1 + \theta)/(3 + \theta^2) \in (2/3, 1]$.
- **$(2,3)$-regular log-supermodular graphical models & SPA fixed points (Sections V-A–V-B & Appendix B)**:
  Formalizes the symmetric ternary log-supermodular local potential $f_0$ (bridged to canonical `ProbabilityTheory.IsLogSupermodular`), $(2,3)$-regular closed normal factor graphs ($3m = 2n$), the uniform SPA fixed-point phase transition at $\theta^* = 1/5$ with roots $\Lambda_0 = 1$ and $\Lambda_\pm$, reciprocity $\Lambda_- = \Lambda_+^{-1}$, linear stability derivatives, full homogeneous SPA fixed-point classification (Lemma 1 and Appendix B), and the analytical Bethe partition sum $Z_{\mathrm{B}}(\mathcal{N}) = (2 + 6\theta)^m / 2^n = ((2 + 6\theta)/\sqrt{8})^m$ for $1/5 \le \theta \le 1$ (Proposition 2).
- **Loop-calculus transform and cycle-code expansion (Section V-C)**:
  Formalizes the Walsh-Hadamard loop-calculus transform (LCT) $\mathcal{N}_{\mathrm{LCT}}$, proves Plancherel invariance $Z(\mathcal{N}_{\mathrm{LCT}}) = Z(\mathcal{N})$, derives the explicit LCT potentials $f_0^{\mathrm{LCT}}$ for $1/5 \le \theta \le 1$ (Lemma 2), establishes the equivalence between valid LCT configurations and codewords of the $(2,3)$-regular binary LDPC cycle code $\mathcal{C}_{\mathrm{LCT}} = \ker_{\mathbb{F}_2}(\mathbf{H})$ (Remark 2), proves $g_{\mathrm{LCT}}(\mathbf{a}) = Z_{\mathrm{B}}(\mathcal{N}) ((2 - 2\theta)/(2 + 6\theta))^{w_{\mathrm{H}}(\mathbf{a})}$ (Lemma 3), and obtains the loop-series expansion of $Z(\mathcal{N})$.
- **Double-cover transform of $\mathcal{N}_{\mathrm{LCT}}$ and ratio bound $\rho(\mathcal{N}) \le 1$ (Section V-D & Appendix C)**:
  Formalizes the $4 \times 4 \times 4$ double-cover transform arrays $\mathbf{T}_{\hat{f}}$, proves their orthogonal Bell-basis characterization, constructs the transformed NFG $\mathcal{N}_{\mathrm{LCT,DCT}}$ over $\{(0,0), (0,1), (1,0), (1,1)\}$, proves the exact second-moment identity $(Z_{\mathrm{B},2}(\mathcal{N}))^2 = Z(\mathcal{N}_{\mathrm{LCT,DCT}})$, constructs the weight-preserving bijection between $\mathcal{C}_{\mathrm{LCT}}$ and $(0,1)$-cycles of $\mathcal{N}_{\mathrm{LCT,DCT}}$, and deduces $\rho(\mathcal{N}) \le 1$ for $1/5 \le \theta \le 1$ (with equality at $\theta = 1$).
- **$(8, 12)$ benchmark model (Section V-E & Appendix D)**:
  Formalizes the concrete $(8, 12)$ regular log-supermodular normal factor graph $\mathcal{N}_{\mathbf{H}}$, verifies that all hypotheses of the $(2,3)$-regular model are jointly satisfied, computes the exact cycle-code cardinality $|\mathcal{C}_{\mathrm{LCT}}(\mathbf{H})| = 32$ and weight enumerator $1 + r^3 + 3r^4 + 6r^5 + 6r^6 + 9r^7 + 6r^8$, and proves the closed-form partition sum $Z(\mathcal{N}_{\mathbf{H}})$ and ratio bound $\rho(\mathcal{N}_{\mathbf{H}}) \le 1$.

## Module Structure & Source Correspondence

| Module | Source Section / Appendix | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv-2509.19910.lean`](Papers/arxiv_2509_19910/) | Root export module | Imports and re-exports all formalization modules |
| [`FactorGraph.lean`](Papers/arxiv_2509_19910/FactorGraph.lean) | Sections I–III, Examples 1–2, Figs. 2–3 | `NormalFactorGraph`, `partitionSum`, `graphCover`, `degreeMBethePartitionSum`, `combBethePartitionSum`, `degreeMBethePartitionSum_one`, `degreeMBethePartitionSum_pow`, `IsSPAFixedPoint`, `spaBethePartitionSum`, `betheRatio`, `telescoping_partial_product`, `telescoping_tendsto`, `geometric_scaling_partial_product`, `geometric_scaling_tendsto`, `example1NFG`, `example2TrivialCover`, `example2IntertwinedCover` |
| [`SingleCycle.lean`](Papers/arxiv_2509_19910/SingleCycle.lean) | Section IV, Proposition 1, Fig. 4, Appendix A | `singleCycleNFG`, `perronEigenvalue`, `secondEigenvalue`, `singleCycle_partitionSum`, `singleCycle_degreeTwoBethePartitionSum`, `singleCycle_spaBethePartitionSum`, `singleCycle_betheRatio`, `singleCycle_betheRatio_taylor`, `isingSingleCycleMatrix`, `isingSingleCycle_isLogSupermodular`, `isingSingleCycle_betheRatio`, `isingSingleCycle_xi_and_limits` |
| [`SingleCycleCovers.lean`](Papers/arxiv_2509_19910/SingleCycleCovers.lean) | Section IV, Proposition 1 Part 3, Appendix A | `singleCycle_combBethePartitionSum`, `singleCycle_combBethePartitionSum_eq_spa`, `singleCycle_betheRatio_comb` |
| [`RegularLogSupermodular.lean`](Papers/arxiv_2509_19910/RegularLogSupermodular.lean) | Sections V-A–V-B, Lemma 1, Proposition 2, Appendix B | `ternaryLogSupermodularPotential`, `ternaryLogSupermodularPotential_isLogSupermodular`, `IsRegularTernaryLogSupermodularNFG`, `handshaking_three_mul_eq_two_mul`, `spaFixedPointPoly_factor`, `spaFixedPoint_regime_ge_fifth`, `spaFixedPoint_regime_lt_fifth`, `spaFixedPointMinus_eq_inv_plus`, `spaFixedPoint_stability_at_one`, `spaFixedPoint_stability_at_pm`, `eq_of_homogeneous_isSPAFixedPoint`, `regularTernary_spaBethePartitionSum` |
| [`LoopCalculus.lean`](Papers/arxiv_2509_19910/LoopCalculus.lean) | Section V-C, Lemmas 2–3, Remark 2 | `hadamardLCTPotential`, `lctNFG`, `partitionSum_lctNFG`, `ternaryPotentialLCT`, `hadamardLCTPotential_ternary_eq`, `incidenceMatrix`, `lctCycleCode`, `validLCTConfig_iff_mem_cycleCode`, `globalFun_lctNFG_of_mem_cycleCode`, `partitionSum_eq_bethe_mul_cycleCodeSum` |
| [`DoubleCoverTransform.lean`](Papers/arxiv_2509_19910/DoubleCoverTransform.lean) | Section V-D, Appendix C | `dctArrayGeneral`, `dctArrayGeneral_eq_basisTransform`, `dctArrayLCTGeneral`, `dctArrayReducedGeneral`, `dctLCTPotential`, `dctLCTNFG`, `sq_degreeTwoBethePartitionSum_eq_partitionSum_dctLCTNFG`, `validZeroOneDCTEquivCycleCode`, `globalFun_dctLCTNFG_of_mem_cycleCode`, `betheRatio_le_one` |
| [`BenchmarkModel.lean`](Papers/arxiv_2509_19910/BenchmarkModel.lean) | Section V-E, Appendix D | `benchmarkIncidenceMatrix`, `benchmarkNFG`, `benchmarkNFG_isRegularTernaryLogSupermodular`, `benchmarkNFG_spaBethePartitionSum`, `benchmarkNFG_cycleCode_card`, `benchmarkNFG_partitionSum_formula`, `benchmarkNFG_betheRatio_le_one` |

## Formalization Notes

None.
