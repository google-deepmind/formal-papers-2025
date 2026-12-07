# Formalization of *Systematic Bernoulli Generator Matrix Codes*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies observed in the compiled source `Systematic_Bernoulli_Generator_Matrix_Codes.tex` (`arXiv:2504.13731v1`).

### 1. BIOS Symmetry Map Condition ($\pi^{-1}(\pi(y)) = y$ vs. Involutivity)

- **Source location**: Section II-A, `Systematic_Bernoulli_Generator_Matrix_Codes.tex:216` (`arXiv:2504.13731v1`).
- **Statement in source**: A BIOS channel is required to satisfy $P_{Y|X}(y \mid 1) = P_{Y|X}(\pi(y) \mid 0)$ for some map $\pi : \mathcal{Y} \to \mathcal{Y}$ with $\pi^{-1}(\pi(y)) = y$.
- **Note**: The condition $\pi^{-1}(\pi(y)) = y$ expresses left-invertibility (injectivity, or bijectivity if $\pi^{-1}$ is a two-sided inverse) rather than involutivity $\pi(\pi(y)) = y$. When $\pi$ is merely a non-involutive bijection on a finite output alphabet, the channel's output symmetry can fail: the partial mutual informations $I_0(1/2)$ and $I_1(1/2)$ can differ, and the uniform input $p = 1/2$ need not maximize $I(p)$ or achieve channel capacity.
- **Lean counterexample**: `Papers.arxiv_2504_13731.exists_bijective_nonInvolutive_partialMutualInfo_ne` in [`BIOSChannel.lean`](Papers/arxiv_2504_13731/BIOSChannel.lean) constructs an explicit ternary-output discrete channel `W : ZMod 2 → PMF (Fin 3)` with `W 0 = (3/4, 1/4, 0)` and `W 1 = (1/4, 0, 3/4)` together with the cyclic shift permutation `π : Fin 3 ≃ Fin 3` (`y ↦ y + 1`). It proves `∀ y, π.symm (π y) = y` and `∀ y, W 1 y = W 0 (π y)`, while `discretePartialMutualInfo0 W (1 / 2) ≠ discretePartialMutualInfo1 W (1 / 2)` and `∃ p ∈ Set.Icc 0 1, discreteMutualInfo W (1 / 2) < discreteMutualInfo W p`.
- **Amended formalization**: `BIOSChannel` in [`BIOSChannel.lean`](Papers/arxiv_2504_13731/BIOSChannel.lean) specifies `involutive_symmMap : Function.Involutive symmMap` (alongside `measurePreserving_symmMap`), under which `partialMutualInfo0_one_half_eq_partialMutualInfo1`, `biosMutualInfo_le_biosCapacity`, and Lemma 1 (`strictMonoOn_partialMutualInfo0`, `isNondegenerate_iff_biosCapacity_pos`) hold.

### 2. Upper Summation Index in Theorem 4 (Eq. (2))

- **Source location**: Section III-C, Theorem 4, Eq. (2), `Systematic_Bernoulli_Generator_Matrix_Codes.tex:296` (`arXiv:2504.13731v1`).
- **Statement in source**: $\mathrm{BER} \geq \frac{1}{k}\sum_{i=0}^{k} Q\left(\frac{\sqrt{\omega_i}}{\sigma}\right)$, where $\omega_i$ is the Hamming weight of the $i$-th row of $[\mathbf{I}~\mathbf{G}]$.
- **Note**: With the paper's 0-based indexing (`(x_0, ..., x_{m-1})` in Section I), a $k \times (k + m)$ matrix $[\mathbf{I}~\mathbf{G}]$ has $k$ rows indexed by $0 \le i \le k - 1$. Summing from $i = 0$ to $i = k$ adds a $(k+1)$-st term (`\omega_k`), which causes the right-hand side to exceed the actual BER of an optimal bit-wise detector.
- **Lean counterexample**: `Papers.arxiv_2504_13731.theorem_BER_bound_index_erratum` in [`FiniteLengthBounds.lean`](Papers/arxiv_2504_13731/FiniteLengthBounds.lean) takes $k = 1$, $m = 0$, $G = 0$ (code $[\mathbf{I}_1] = (1)$ with $\omega_0 = 1$) and the sign-threshold decoder, proving that its exact BER equals `Q(1 / σ)` for all `σ > 0`, which is strictly less than `(∑ i ∈ Finset.range (1 + 1), Q(Real.sqrt (ω i) / σ)) / 1` for every nonnegative sequence `ω` with `ω 0 = 1`.
- **Amended formalization**: `theorem_BER_bound` and `theorem_BER_bound_sum` in [`FiniteLengthBounds.lean`](Papers/arxiv_2504_13731/FiniteLengthBounds.lean) sum over `i : Fin k` ($0 \le i \le k - 1$).

### 3. Undirected-Edge Normalization of Joint Degree Distribution (Eq. (50) vs. $r \in [-1, 1]$)

- **Source location**: Section VI-A, Eq. (50), `Systematic_Bernoulli_Generator_Matrix_Codes.tex:856` and `line 871` (`arXiv:2504.13731v1`).
- **Statement in source**: For a bipartite graph with $N$ nodes and $M$ undirected edges, the text defines $e_{ij} = M_{ij} / M$ (where $M_{ij}$ counts edges connecting degree-$i$ and degree-$j$ nodes), defines $r = \frac{1}{\sigma_q^2}\sum_{ij} ij(e_{ij} - q_i q_j)$, and states that $r$ ranges from $-1$ to $+1$.
- **Note**: Counting ordered degree pairs $(i, j)$ per undirected edge gives $\sum_{i,j} M_{ij} = 2M$, so dividing by $M$ instead of $2M$ yields $\sum_{i,j} e_{ij} = 2 \neq 1$ and allows $r$ to exceed $+1$. Following Newman's definition requires normalizing oriented edges (darts) by $2M$, so that $\sum_{i,j} e_{ij} = 1$ with marginals $\sum_j e_{ij} = q_i$.
- **Lean counterexample**: `Papers.arxiv_2504_13731.naiveUndirectedAssortativity_path3_gt_one` in [`Assortativity.lean`](Papers/arxiv_2504_13731/Assortativity.lean) evaluates `naiveUndirectedJointDist` (`M_{ij} / M`) and `naiveUndirectedAssortativity` on the 3-vertex path `path3Graph` (isomorphic via `bgmBipartiteGraphOneTwoIsoPath3` to `bgmBipartiteGraph (allOnesMatrix 1 2)` with $M = 2$ edges), proving `∑ i ∈ range 4, ∑ j ∈ range 4, naiveUndirectedJointDist path3Graph i j = 2`, `naiveUndirectedAssortativity path3Graph = 7`, and `1 < naiveUndirectedAssortativity path3Graph`, while Newman's dart-normalized `assortativityCoeff path3Graph = -1`.
- **Amended formalization**: `jointDegreeDist` and `assortativityCoeff` in [`Assortativity.lean`](Papers/arxiv_2504_13731/Assortativity.lean) normalize over `SimpleGraph.Dart` (`2 * |E|` darts), yielding `sum_jointDegreeDist_eq_one` and `assortativityCoeff_mem_Icc` (`-1 ≤ r ≤ 1` universally).

## Source & Attribution

- **Title**: *Systematic Bernoulli Generator Matrix Codes*
- **Author(s)**: Yixin Wang, Fanhui Meng, Xiao Ma
- **Copyright**: Copyright © 2025 Yixin Wang, Fanhui Meng, Xiao Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13731 (`arXiv:2504.13731v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2504.13731v1` (`Systematic_Bernoulli_Generator_Matrix_Codes.tex`).
- **Namespace**: All declarations live strictly in `namespace Papers.arxiv_2504_13731`.
- **Mathematical coverage**: Formalizes every compiled theorem, corollary, definition, and analytical lemma of the paper:
  - Definition 1 (`matrixDensity`) and ensemble concentration (`chebyshev_matrixDensity`, `prob_abs_matrixDensity_sub_le`);
  - Lemma 1, Lemma 2 (including Appendix monotonicity), Theorem 6, and Theorem 7;
  - Theorem 1, Theorem 2, Theorem 3, and Corollary 1 (`bpc_capacity_achieving`) plus the Section IV-E Eq. (38) `(3, 6)`-regular LDPC threshold witness;
  - Theorem 4, Theorem 5 (with greedy orthogonal row selection), and Section V-A IOWEF/BPC ensemble weight enumerator identities (Eqs. (39), (40), (42));
  - Section VI-A bipartite Tanner graph assortativity coefficient (`assortativityCoeff`, `assortativityCoeff_mem_Icc`, unbalanced biregular `r = -1`, `k = m` witnesses) and Section VI-B configuration-model probability kernel (Eq. (53)).
- **Excluded empirical/heuristic material**: Numerical belief-propagation, population-dynamics, and concatenated Hamming simulation plots (Section V-D Example 1 / Fig. 2, Section VI-C Examples 2–4 / Figs. 4–8) are empirical simulation results rather than mathematical theorems and are not formalized. In Section VI-B, the configuration-model probability kernel is formalized (`configModelWeight`, `configModelProb`, `configModelPosKernel`), whereas the heuristic binary-search loop of Algorithm 1 is not claimed as a convergence theorem. Commented-out `\begin{comment}` draft sections in the `.tex` source are ignored. Three minor compiled formalization notes in `arXiv:2504.13731v1` are documented with Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Module | Paper Sections & Results | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2504_13731.lean` | Root umbrella | Re-exports all 8 submodules in `Papers.arxiv_2504_13731` |
| [`BIOSChannel.lean`](Papers/arxiv_2504_13731/BIOSChannel.lean) | Sec. II-A, Sec. IV-A (Lemma 1), BSC/noiseless instances, Note 1 | `BIOSChannel`, `BIOSChannel.partialMutualInfo0`, `BIOSChannel.biosCapacity`, `BIOSChannel.strictMonoOn_partialMutualInfo0`, `exists_bijective_nonInvolutive_partialMutualInfo_ne` |
| [`BlockDecoding.lean`](Papers/arxiv_2504_13731/BlockDecoding.lean) | Sec. II-A, IV-D, V-C (memoryless product, BER/FER, MLD Bayes optimality) | `BIOSChannel.blockMeasure`, `sysBlockMeasure`, `frameErrorRate`, `bitErrorRate`, `densityMLDecoder`, `frameErrorRate_le_of_isDensityMLDecoder` |
| [`PartialErrorExponent.lean`](Papers/arxiv_2504_13731/PartialErrorExponent.lean) | Def. 1, Sec. IV-B/C (Lemma 2, Theorem 6, Theorem 7) | `matrixDensity`, `bernoulliMatrixPMF`, `paritySuccessProb`, `lemma_for_rho`, `partialErrorExponent`, `partial_error_exponent`, `lcdaList`, `theorem_for_SBGMC` |
| [`CodingTheorems.lean`](Papers/arxiv_2504_13731/CodingTheorems.lean) | Sec. II-B (Theorem 1), Sec. V-A (Eqs. (40), (42)) | `ensembleIOWEF`, `ensembleBPCWeightEnum`, `expectation_matrixIOWEF`, `expectation_bpcWeightEnum`, `general_theorem`, `general_theorem_fromCols` |
| [`TwoChannelCoding.lean`](Papers/arxiv_2504_13731/TwoChannelCoding.lean) | Sec. III-A / IV-D (two-step decoder & Theorem 2) | `twoStepDecoder`, `twoChannel_SBGMC_coding_theorem`, `main_theorem`, `main_theorem_fromCols` |
| [`BPCCoding.lean`](Papers/arxiv_2504_13731/BPCCoding.lean) | Sec. III-B / IV-E (Theorem 3, Corollary 1, Eq. (38)), joint domain witness | `LDPC_theorem`, `bpcCode`, `frameErrorRate_bpcCode_eq`, `bpc_capacity_achieving`, `regular_ldpc_threshold_iff`, `regular_3_6_ldpc_threshold_witness`, `intended_domain_joint_witness` |
| [`FiniteLengthBounds.lean`](Papers/arxiv_2504_13731/FiniteLengthBounds.lean) | Sec. III-C, V-A/B/C (IOWEF, BPSK-AWGN, Theorem 4, Theorem 5, greedy orthogonal selector, Note 2) | `matrixIOWEF`, `bpskAwgnBIOSChannel`, `theorem_BER_bound`, `theorem_BER_bound_index_erratum`, `theorem_FER_bound`, `greedyOrthogonalRows`, `theorem_FER_bound_greedy` |
| [`Assortativity.lean`](Papers/arxiv_2504_13731/Assortativity.lean) | Sec. VI-A/B (Eq. (50), assortativity coefficient, Eq. (53), Note 3) | `bgmBipartiteGraph`, `assortativityCoeff`, `assortativityCoeff_mem_Icc`, `assortativityCoeff_biregular_bipartite_eq_neg_one`, `configModelPosKernel`, `naiveUndirectedAssortativity_path3_gt_one` |

## Upstream Canonical Carriers Reused

- Binary linear codes, generator/parity-check matrices, and information sets: `TauCeti.LinearCode`, `Matrix.generatedBy`, `Matrix.checkedBy`, `TauCeti.exists_isInformationSet` (`TauCeti.InformationTheory.Coding.*`).
- Discrete channel mutual information, capacity, and binary $q$-ary entropy: `InformationTheory.DiscreteChannel`, `channelMutualInfo`, `infoCapacity`, `binarySymmetricChannel` (`PaperLib.InformationTheory.ChannelCapacity.Defs`), `Real.qaryEntropyBase` (`PaperLib.InformationTheory.Coding.CoveringRate`).
- Gaussian distributions, Q-function, and Hamming weights: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianQ` (`Mathlib`, `TauCeti.Probability.Distributions.Gaussian.*`, `PaperLib.Probability.GaussianTail.MillsRatio`), `hammingNorm` (`Mathlib.InformationTheory.Hamming`, `TauCeti.InformationTheory.Hamming`).
- Bipartite Tanner graphs: `SimpleGraph`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.degree`, `SimpleGraph.Dart` (`Mathlib.Combinatorics.SimpleGraph.*`).
