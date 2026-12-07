# Category Theory for Supercomputing: The Tensor Product of Linear BSP Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Category Theory for Supercomputing: The Tensor Product of Linear BSP
Algorithms* (`arXiv:2510.00979`), developed entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero conjecture
axioms.

## Source & Attribution

- **Title**: *Category Theory for Supercomputing: The Tensor Product of Linear BSP Algorithms*
- **Author(s)**: Thomas Koopman, Rob H. Bisseling, Sven-Bodo Scholz
- **Copyright**: Copyright © 2025 Thomas Koopman, Rob H. Bisseling, Sven-Bodo Scholz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00979 (`arXiv:2510.00979v1`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, categorical diagrams, algebraic decompositions,
main theorems, and parallel algorithm derivations of `arXiv:2510.00979` (`paper.tex`),
including:

- The free-forgetful categorical interpretation of distributed arrays, data distributions,
  computation supersteps, communication supersteps, and linear BSP algorithms (`Definition 1`,
  Sections 1.2 and 3.1–3.5).
- The tensor product theorem for linear BSP algorithms (`Theorem 1`, Section 4, together with the
  heterogeneous-schedule padding construction and Eq. (4.1) / Figures 4.1–4.3).
- Rank-1 and rank-$d$ Discrete Fourier Transforms (`dft1D`, bridged to Mathlib's `ZMod.dft`, and
  `dftRankD`), the sequential four-step FFT (`Algorithm 2.1`), and the parallel four-step FFT in
  rank $1$ (`Algorithm 2.2`) and arbitrary rank $d$ (`Algorithm 5.1`).
- Makhoul's mirror-extension rank-1 DCT-II (`Section 5.2`), its rank-1 linear BSP parallelization
  (`Section 5.2.1`), and the repaired rank-$d$ parallel DCT-II (`Section 5.2.2` & `Algorithm 5.2`).

Two literal formula discrepancies in the final local extraction stage of Section 5.2.2
(`paper.tex:815`) and Algorithm 5.2 (`paper.tex:850`) are formally refuted on genuine carriers
under standard Lean axioms and repaired so that all rank-$d$ DCT-II correctness results hold; see
[Formalization Notes](#formalization-notes) for full details.

## Module Map

| File | Contents |
| :--- | :--- |
| [../arxiv-2510.00979.lean](Papers/arxiv_2510_00979/) | Root export importing all five formalization modules |
| [LinearBSP.lean](Papers/arxiv_2510_00979/LinearBSP.lean) | Categorical free-forgetful bridges, `Distribution`, `cyclicDistribution`, `ComputationSuperstep`, `CommunicationSuperstep`, `LinearBSPAlgorithm`, `LinearBSPAlgorithm.seqComp`, `LinearBSPAlgorithm.padScheduleTo` |
| [Transforms.lean](Papers/arxiv_2510_00979/Transforms.lean) | `omega`, `dft1D`, `dft1D_eq_zmod_dft`, `dftRankD`, tensor-product diagrams, sequential four-step FFT (`sequentialFourStepFFT`), `dctII1D`, `dctIIRankD`, Makhoul decomposition (`makhoulExtend`, `makhoulExtract`, `makhoul_dctII_eq`) |
| [TensorProduct.lean](Papers/arxiv_2510_00979/TensorProduct.lean) | Naturality of `PiTensorProduct.ofDirectSumEquiv`, `tensorDirectSumFreeEquiv`, `Distribution.piTensor`, `ComputationSuperstep.piTensor`, `CommunicationSuperstep.piTensor`, `LinearBSPAlgorithm.piTensor`, `LinearBSPAlgorithm.piTensorPadded`, `rankDTensorBSP`, `rankDCyclicScaleTransposeBSP` |
| [RankOneAlgorithms.lean](Papers/arxiv_2510_00979/RankOneAlgorithms.lean) | SPMD array execution bridges, `rankOneFourStepBSP` (Algorithm 2.2), and `rankOneDCTIIBSP` (Section 5.2.1) |
| [Applications.lean](Papers/arxiv_2510_00979/Applications.lean) | `exists_piTensorPadded_computesOnArrays`, `exists_piTensorPadded_computes`, `rankDFourStepBSP` (Algorithm 5.1), repaired `rankDDCTIIBSP` (Algorithm 5.2), standard-Lean-axioms literal-formula counterexamples, and 2D non-vacuity witnesses |

Upstream shared carriers reused directly include `PiTensorProduct.piFunEquiv` from
`PaperLib.LinearAlgebra.PiTensorProduct.Basic`, `ZMod.dft` from `Mathlib.Analysis.Fourier.ZMod`,
`ModuleCat.free`/`CategoryTheory.forget`/`ModuleCat.adj` from
`Mathlib.Algebra.Category.ModuleCat.Adjunctions`, `PiTensorProduct.ofDirectSumEquiv` from
`Mathlib.LinearAlgebra.PiTensorProduct.DirectSum`, and `PiTensorProduct.ofFinsuppEquiv'` from
`Mathlib.LinearAlgebra.PiTensorProduct.Finsupp`.

## Source Correspondence

| Source Reference (`paper.tex`) | Mathematical Content | Lean Declarations (`Papers.arxiv_2510_00979.*`) |
| :--- | :--- | :--- |
| Section 1.1, Eq. (1.1) (`eq:higher-rank-DFT`) & diagrams | Rank-1 & rank-$d$ DFT, universal property & functoriality of tensor products | `dft1D`, `dft1D_eq_zmod_dft`, `dftRankD`, `existsUnique_linear_comp_tprod_eq`, `piTensorMap_tprod_eq`, `piTensor_dft1D_eq_dftRankD` |
| Section 1.2, Figs. 1.1–1.2 (`alg:cyclic`, `fig:cyclic`) | Rank-1 cyclic distribution and $n = 9, p = 3$ initialization example | `Distribution`, `cyclicDistribution`, `cyclicDistribution_localView_init`, `cyclicDistribution_nine_three_blocks` |
| Section 2, Algorithm 2.1 (`chp1:four step sequential`) | Sequential four-step FFT framework for $p^2 \mid n$ | `sequentialFourStepFFT`, `sequentialFourStepFFT_strided_apply`, `sequentialFourStepFFT_eq_dft1D` |
| Section 2, Algorithm 2.2 (`chp1:four step parallel`) & chases | Rank-1 parallel four-step FFT, index chases, and SPMD equivalence | `fourStepLocalStep0Map`, `fourStepComm1`, `fourStep_step3_index_chase`, `fourStep_step4_index_chase`, `parallelFourStepSPMD`, `rankOneFourStepBSP`, `rankOneFourStepBSP_viewEquiv_eq_spmd`, `rankOneFourStepBSP_computesOnArrays`, `rankOneFourStepBSP_eq_sequentialFourStepFFT` |
| Sections 3.1–3.4, Figs. 3.1–3.3 (`diag:distr`, `diag:bsp_comp`, `diag:bsp_comm`) | Free-forgetful functors, distributions, computation & communication supersteps | `forget_free_obj`, `forget_free_map_apply`, `free_adj_forget_homEquiv`, `sigmaFreeEquivDirectSum`, `directSumEquivPiFree`, `ComputationSuperstep`, `CommunicationSuperstep`, diagram commutation theorems |
| Section 3.5, Definition 1 (`defi:linear-bsp`) | Linear BSP algorithm, sequential composition, and schedule padding | `SuperstepKind`, `SuperstepSeq`, `LinearBSPAlgorithm`, `LinearBSPAlgorithm.runGlobal_eq_globalLinearMap`, `LinearBSPAlgorithm.seqComp`, `ScheduleEmbedding`, `LinearBSPAlgorithm.padScheduleTo`, `LinearBSPAlgorithm.padScheduleTo_computes` |
| Section 4, Theorem 1 (`thm:tensor-of-bsp`), Eq. (4.1) (`eq:tensor-dsum`), Figs. 4.1–4.3 | Tensor product of distributions, supersteps, and linear BSP algorithms + padding | `ofDirectSumEquiv_naturality`, `tensorDirectSumFreeEquiv`, `Distribution.piTensor`, `ComputationSuperstep.piTensor`, `CommunicationSuperstep.piTensor`, `LinearBSPAlgorithm.piTensor`, `LinearBSPAlgorithm.piTensor_computes`, `LinearBSPAlgorithm.piTensorPadded_computes`, `exists_piTensorPadded_computes`, `exists_piTensorPadded_computesOnArrays`, `rankDTensorBSP` |
| Section 5.1, Algorithm 5.1 (`chp1:four step parallel:tensor`) | Rank-$d$ parallel four-step FFT framework | `rankDTwiddleMulMap`, `rankDFourStepLocalStep0Map`, `rankDFourStepLocalStep2Map`, `parallelRankDFourStepSPMD`, `rankDFourStepBSP`, `rankDFourStepBSP_viewEquiv_eq_spmd`, `rankDFourStepBSP_computesOnArrays`, `rankDFourStepBSP_computes` |
| Section 5.2, Eq. (5.1) (`eq:dct-ii`) | Rank-1 & rank-$d$ DCT-II and Makhoul's mirror-extension factorization | `dctII1D`, `dctIIRankD`, `piTensor_dctII1D_eq_dctIIRankD`, `makhoulExtend`, `makhoulExtract`, `makhoul_dctII_eq` |
| Section 5.2.1 | Rank-1 parallel DCT-II via duplication, reversal communication, and phase scaling | `dctLocalDupMap`, `dctReversalComm`, `cyclic_reversal_index_eq`, `dctExtendStageBSP`, `dctLocalExtractMap`, `dctExtractStageBSP`, `parallelDCTIISPMD`, `rankOneDCTIIBSP`, `rankOneDCTIIBSP_computesOnArrays`, `rankOneDCTIIBSP_computes` |
| Section 5.2.2, Algorithm 5.2 (`alg:dct:tensor`) — **repaired** (see [Formalization Notes](#formalization-notes)) | Rank-$d$ parallel DCT-II and counterexamples to literal formulas | `rankDDCTLocalDupMap`, `rankDDCTLocalExtractMap`, `rankDDCTIIBSP_eq_seqComp`, `parallelRankDDCTIISPMD`, `rankDDCTIIBSP`, `rankDDCTIIBSP_viewEquiv_eq_spmd`, `rankDDCTIIBSP_computesOnArrays`, `rankDDCTIIBSP_computes`, `literalAlg52DCTIISPMD_ne_dctIIRankD_one_one`, `literalAlg52DCTIISPMD_ne_dctIIRankD_two_two`, `literalSec522DCTIISPMD_ne_dctIIRankD_two_two` |

## Non-Vacuity & Benchmark Witnesses

- `cyclicDistribution_nine_three_blocks` ([LinearBSP.lean](Papers/arxiv_2510_00979/LinearBSP.lean)): $n = 9, p = 3$ cyclic distribution matching Figure 1.2.
- `rankDCyclicScaleTransposeBSP_globalLinearMap_single` ([TensorProduct.lean](Papers/arxiv_2510_00979/TensorProduct.lean)): $d$-dimensional cyclic basis scaling and transpose benchmark.
- `fourStepComm1_eight_two_routing` and `rankOneFourStepBSP_eight_two_and_nine_three` ([RankOneAlgorithms.lean](Papers/arxiv_2510_00979/RankOneAlgorithms.lean)): $n = 8, p = 2$ and $n = 9, p = 3$ rank-1 four-step FFT instantiations.
- `dctReversalComm_six_two_routing` and `rankOneDCTIIBSP_six_two_and_nine_three` ([RankOneAlgorithms.lean](Papers/arxiv_2510_00979/RankOneAlgorithms.lean)): $n = 6, p = 2$ (illustrating $p^2 \mid 2n$ when $p^2 \nmid n$) and $n = 9, p = 3$ rank-1 DCT-II instantiations.
- `exists_piTensorPadded_witness_2d` ([Applications.lean](Papers/arxiv_2510_00979/Applications.lean)): heterogeneous-schedule tensor-product witness combining a $1$-step computation algorithm (`[.computation]`) over $2$ processors and a $3$-step four-step FFT (`[.computation, .communication, .computation]`) over $3$ processors.
- `rankDFourStepBSP_witness_2d` and `rankDDCTIIBSP_witness_2d` ([Applications.lean](Papers/arxiv_2510_00979/Applications.lean)): non-degenerate $2$-dimensional $4 \times 9$ DFT and $2 \times 9$ DCT-II algorithms distributed across a $2 \times 3$ processor grid.

## Formalization Notes

This note documents two literal formula discrepancies identified while formalizing Section 5.2.2
and Algorithm 5.2 of Thomas Koopman, Rob H. Bisseling, and Sven-Bodo
Scholz, *Category Theory for Supercomputing: The Tensor Product of Linear BSP Algorithms*
(`arXiv:2510.00979`). Both discrepancies affect only the final local post-DFT extraction step of
the rank-$d$ parallel DCT-II and are repaired in the formalization so that all downstream
rank-$d$ DCT-II theorems hold under standard Lean axioms.

### 1. Local vs. Global Frequency Index in Section 5.2.2 (`paper.tex:815`)

- **Source location**: `paper.tex`, Section 5.2.2 (*Tensor
  Product*), line 815 (`arXiv:2510.00979`).
- **Source statement**: The final extraction factor for processor $P(s)$ writes
  $$\mathbb{C}^{2n/p} \cong \mathbb{C}^{n/p} \oplus \mathbb{C}^{n/p}
    \xrightarrow{\pi_1} \mathbb{C}^{n/p}
    \xrightarrow{\cdot \frac{1}{2}\omega_{2n_l}^{k_l/2}} \mathbb{C}^{n/p},$$
  using the local index $k_l \in [n_l / p_l]$ in the exponent of $\omega_{2n_l}$.
- **Discrepancy**: Under the rank-$d$ cyclic distribution
  $\phi_l(s_l, k_l) = s_l + k_l p_l$, local slot $k_l$ on processor $P(s)$ holds global frequency
  index $q_l = s_l + k_l p_l$. By Makhoul's sequential formula (`paper.tex:744`), coordinate $q_l$
  must be multiplied by $\frac{1}{2}\omega_{2n_l}^{q_l/2} = \frac{1}{2}\omega_{2n_l}^{(s_l + k_l p_l)/2}$,
  which depends on the processor coordinate $s_l$ whenever $p_l > 1$.
- **Formal refutation under standard Lean axioms**:
  `Papers.arxiv_2510_00979.literalSec522DCTIISPMD_ne_dctIIRankD_two_two` (in
  [Applications.lean](Papers/arxiv_2510_00979/Applications.lean)) instantiates all standing assumptions
  ($d = 1$, $n = ![2]$, $p = ![2]$, where $0 < 2$ and $2^2 \mid 2 \cdot 2$) on the unit impulse
  $X(0) = 1$, $X(1) = 0$. At global index $1$ ($s_0 = 1$, $k_0 = 0$), the literal formula
  `Papers.arxiv_2510_00979.literalSec522DCTIISPMD` evaluates to $(1 + i) / 2$ (non-real, with
  imaginary part $1/2 \neq 0$), whereas `dctIIRankD ![2] X ![1] = Real.cos (Real.pi / 4)`.
- **Repaired statement**: Evaluate the processor-$s$-dependent local extraction map at the global
  cyclic frequency index $s_l + k_l p_l$:
  $$\cdot \frac{1}{2}\omega_{2n_l}^{(s_l + k_l p_l)/2}$$
  (`Papers.arxiv_2510_00979.dctLocalExtractMap` in [RankOneAlgorithms.lean](Papers/arxiv_2510_00979/RankOneAlgorithms.lean)
  and `Papers.arxiv_2510_00979.rankDDCTLocalExtractMap` in [Applications.lean](Papers/arxiv_2510_00979/Applications.lean)).

### 2. Omitted $\frac{1}{2}$ Factor and Local Index in Algorithm 5.2 (`paper.tex:850`)

- **Source location**: `paper.tex`, Algorithm 5.2, line 850 (`arXiv:2510.00979`).
- **Source statement**: Algorithm 5.2 states
  $$Y^{(s)}[k] = \prod_{l=1}^d \omega_{2n_l}^{k_l/2} Z^{(s)}[k].$$
- **Discrepancy**: In addition to writing the local index $k_l$ instead of $s_l + k_l p_l$, line
  850 omits the scalar factor $\frac{1}{2}$ per dimension (already present in Makhoul's formula at
  `paper.tex:744` and in Section 5.2.2 at `paper.tex:815`), introducing an overall $2^d$ factor
  error even on $p = (1, \dots, 1)$.
- **Formal refutations under standard Lean axioms**:
  - `Papers.arxiv_2510_00979.literalAlg52DCTIISPMD_ne_dctIIRankD_one_one` (in
    [Applications.lean](Papers/arxiv_2510_00979/Applications.lean)) exhibits $d = 1$, $n = ![1]$, $p = ![1]$ on
    $X \equiv 1$: at index $0$, `Papers.arxiv_2510_00979.literalAlg52DCTIISPMD` returns $2$,
    whereas `dctIIRankD ![1] X ![0] = 1`.
  - `Papers.arxiv_2510_00979.literalAlg52DCTIISPMD_ne_dctIIRankD_two_two` exhibits $d = 1$,
    $n = ![2]$, $p = ![2]$ on $X(0) = 1$, $X(1) = 0$: at index $0$, `literalAlg52DCTIISPMD`
    returns $2$, whereas `dctIIRankD ![2] X ![0] = 1`.
- **Repaired statement**: Multiply by $\frac{1}{2}\omega_{2n_l}^{(s_l + k_l p_l)/2}$ across
  dimensions $l = 1, \dots, d$:
  $$Y^{(s)}[k] = \left(\prod_{l=1}^d \frac{1}{2}\omega_{2n_l}^{(s_l + k_l p_l)/2}\right) Z^{(s)}[k].$$
  Under this repair, `Papers.arxiv_2510_00979.rankDDCTIIBSP` and
  `Papers.arxiv_2510_00979.parallelRankDDCTIISPMD` compute `dctIIRankD n` for all ranks $d$,
  array extents $n$, and processor grids $p$ satisfying $\forall l, 0 < p_l$ and
  $\forall l, p_l^2 \mid 2n_l$ (`Papers.arxiv_2510_00979.rankDDCTIIBSP_computesOnArrays`,
  `Papers.arxiv_2510_00979.rankDDCTIIBSP_computes`, with joint 2D witness
  `Papers.arxiv_2510_00979.rankDDCTIIBSP_witness_2d`).
