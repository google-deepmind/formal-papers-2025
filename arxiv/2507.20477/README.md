# Formalization of `arXiv:2507.20477v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor mathematical discrepancies identified while formalizing Maojun Zhang, Guangxu Zhu, Xiaoming Chen, Kaibin Huang, and Zhaoyang Zhang, *"Rethinking Multi-User Communication in Semantic Domain: Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising"* (`arXiv:2507.20477v1`, `SGDJSCC_arxiv.tex`).

### 1. Conjugation of the $90^\circ$ Rotation Matrix under General User Permutations (Section III.B, Lemma 1 Proof)

- **Source location**: `SGDJSCC_arxiv.tex`, Section III.B, proof of Lemma 1, lines 312–314.
- **Note**: The proof writes $\mathcal{C}_k^{-1}(j \mathcal{C}_m(\mathbf{f}_m)) = \mathbf{P}\mathcal{C}_k^{-1}(\mathcal{C}_m(\mathbf{f}_m))$ with the unpermuted block matrix $\mathbf{P} = \begin{bmatrix} \mathbf{0} & -\mathbf{I}_N \\ \mathbf{I}_N & \mathbf{0} \end{bmatrix}$. For a general coordinate permutation $\sigma_k$, multiplying the complex symbol vector by $j$ acts on the unshuffled real feature space via the conjugated matrix $\mathbf{P}_k = \boldsymbol{\Pi}_k^T \mathbf{P} \boldsymbol{\Pi}_k$, which equals $\mathbf{P}$ when $\sigma_k$ equals the identity (`userRot90Matrix_one`), but differs in general.
- **Counterexample and formalization**: In [SymbolMapping.lean](Papers/arxiv_2507_20477/SymbolMapping.lean), `symbolUnmap_I_smul_ne_rot90Matrix_swap` provides a concrete $N = 1$ witness ($\sigma_k$ swapping the two coordinates) where $\mathcal{C}_k^{-1}(j \mathbf{y}) \neq \mathbf{P} \mathcal{C}_k^{-1}(\mathbf{y})$, while `symbolUnmap_I_smul` proves the exact identity $\mathcal{C}_k^{-1}(j \mathbf{y}) = \mathbf{P}_k \mathcal{C}_k^{-1}(\mathbf{y})$. Because $\mathbf{P}_k$ remains orthogonal ($\mathbf{P}_k^T \mathbf{P}_k = \mathbf{I}_{2N}$) and skew-symmetric ($\mathbf{P}_k + \mathbf{P}_k^T = \mathbf{0}$), the distributional conclusion of Lemma 1 holds unchanged.

### 2. Linear Dependence of In-Phase and Quadrature Interference Components (Section III.B, Lemma 1 Proof)

- **Source location**: `SGDJSCC_arxiv.tex`, Section III.B, proof of Lemma 1, lines 310–316.
- **Note**: The interference from user $m \neq k$ is split into $(a) = \cos(\phi_{k,m}-\phi_{k,k})|\mathbf{h}_k^H\mathbf{v}_m| X_{k,m}$ and $(b) = \sin(\phi_{k,m}-\phi_{k,k})|\mathbf{h}_k^H\mathbf{v}_m| \mathbf{P}_k X_{k,m}$, where $X_{k,m} = \mathcal{C}_k^{-1}(\mathcal{C}_m(\mathbf{f}_m))$, and the proof appeals to independence and additivity of Gaussian components to conclude that $(a) + (b) \sim \mathcal{N}(\mathbf{0}, |\mathbf{h}_k^H\mathbf{v}_m|^2 \mathbf{I})$. Because $(a)$ and $(b)$ are deterministic linear images of the same random vector $X_{k,m}$, they are not independent.
- **Counterexample and formalization**: In [GaussianInterference.lean](Papers/arxiv_2507_20477/GaussianInterference.lean), `not_indepFun_cos_sin_userRot90_stdGaussian` and `exists_not_indepFun_cos_sin_userRot90` prove for $N = 1$, $\theta = \pi/4$, and $X \sim \mathcal{N}(0, \mathbf{I}_2)$ that $\cos(\pi/4) X$ and $\sin(\pi/4) \mathbf{P}_1 X$ are not independent, while `hasLaw_userPhaseMatrix_multivariateGaussian` proves directly that their sum $(\cos\theta\,\mathbf{I} + \sin\theta\,\mathbf{P}_k) X_{k,m}$ has law $\mathcal{N}(\mathbf{0}, \mathbf{I})$ because $\cos\theta\,\mathbf{I} + \sin\theta\,\mathbf{P}_k$ is orthogonal (`isOrthogonal_userPhaseMatrix`).

### 3. Complex Gaussian Noise Covariance Convention (Section II-A and Section III.B, Lemma 1)

- **Source location**: `SGDJSCC_arxiv.tex`, Section II-A, Eq. (4) (line 201) and Section III.B, proof of Lemma 1 (line 317).
- **Note**: The channel model writes $n \sim \mathcal{CN}(0, 1)$ (unit-power circularly symmetric complex Gaussian, with real and imaginary parts each having variance $1/2$), while line 317 asserts $\mathbf{f}_{k,\mathrm{noise}} = \mathcal{C}_k^{-1}(\sigma e^{-j\phi}\mathbf{n}) \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I})$. Under unit-energy $\mathcal{CN}(0, \mathbf{I}_N)$, the demapped real vector $\mathcal{C}_k^{-1}(\sigma e^{-j\phi}\mathbf{n})$ has covariance $(\sigma^2 / 2)\mathbf{I}_{2N}$, whereas covariance $\sigma^2 \mathbf{I}_{2N}$ corresponds to $\mathbf{n} \sim \mathcal{CN}(0, 2\mathbf{I}_N)$ (variance $1$ per real and imaginary component).
- **Counterexample and formalization**: In [GaussianInterference.lean](Papers/arxiv_2507_20477/GaussianInterference.lean), `not_hasLaw_symbolUnmap_unit_cn_stdGaussian` proves for $N = 1$ that `symbolUnmap 1` applied to `properComplexGaussianMeasure 0 1` ($\mathcal{CN}(0, 1)$) does not yield `multivariateGaussian 0 1`. Both conventions are formalized faithfully: `received_latent_feature_lemma` under $\mathcal{CN}(0, 2\mathbf{I}_N)$ with amplitude $\tau_k = \sqrt{\sum_{m \neq k}|\mathbf{h}_k^H\mathbf{v}_m|^2 + \sigma^2}$, and `received_latent_feature_unit_cn` under $\mathcal{CN}(0, \mathbf{I}_N)$ with amplitude $\sqrt{\sum_{m \neq k}|\mathbf{h}_k^H\mathbf{v}_m|^2 + \sigma^2 / 2}$.

### 4. Domain Condition for the $e > 1$ Majorization-Minimization Surrogate (Section III.C)

- **Source location**: `SGDJSCC_arxiv.tex`, Section III.C, line 427.
- **Note**: For $e > 1$, the surrogate $\zeta(\Gamma_k, \Gamma_k^0)$ uses $D(\Gamma_k^0) = a + \frac{b(1-e)(\Gamma_k^0)^e}{c(1-e)(\Gamma_k^0)^e + 1}$, $E(\Gamma_k^0) = \frac{be(\Gamma_k^0)^{e-1}}{c(1-e)(\Gamma_k^0)^e + 1}$, $F(\Gamma_k^0) = ce(\Gamma_k^0)^{e-1}$, and $G(\Gamma_k^0) = c(1-e)(\Gamma_k^0)^e + 1$, omitting the positivity condition $c(1-e)(\Gamma_k^0)^e + 1 > 0$. When $c(1-e)(\Gamma_k^0)^e + 1 < 0$, the denominator $G(\Gamma_k^0)$ and scale $E(\Gamma_k^0)$ become negative and the lower bound $\zeta(\gamma, \gamma_0) \le S(\gamma)$ reverses.
- **Counterexample and formalization**: In [SemanticUtility.lean](Papers/arxiv_2507_20477/SemanticUtility.lean), `mmSurrogate_gt_logisticUtility_counterexample` exhibits $(a, b, c, e, \gamma_0, \gamma) = (0, 1, 1, 2, 2, 1/4)$ where $c(1-e)\gamma_0^e + 1 = -3 < 0$ and $S(\gamma) = 1/17 < 3/2 = \zeta(\gamma, \gamma_0)$, while `mmSurrogate_le_logisticUtility` proves the global minorization inequality under the explicit condition `1 < e → 0 < c * (1 - e) * γ₀ ^ e + 1` (and in [SemanticBeamforming.lean](Papers/arxiv_2507_20477/SemanticBeamforming.lean), `exists_beamforming_iteration_witness` instantiates a concrete $e = 2 > 1$ witness where this condition holds jointly).

### 5. Typographical Omissions in Auxiliary Update, User Grouping, and Weighted SINR Formulas (Sections III.C and IV)

- **Source location**: `SGDJSCC_arxiv.tex`, Eq. (17) (line 439), Algorithm 3 step 3 (line 523), Algorithm 4 step 3 (line 572), and line 592.
- **Note**:
  1. In Eq. (17) (line 439) and Algorithm 4 step 3 (line 572), the denominator of the auxiliary variable $r_k$ is printed with $F(\Gamma_k^0)|\mathbf{h}_k^H\mathbf{v}_k|$ instead of $F(\Gamma_k^0)|\mathbf{h}_k^H\mathbf{v}_k|^2$ (whereas the objective $\mathbf{P5}$ on line 435 contains the squared term $F(\Gamma_k^0)|\mathbf{h}_k^H\mathbf{v}_k|^2$).
  2. On line 592, the weighted SINR $\bar{\gamma}_k$ is printed with $|\mathbf{h}_k^H\mathbf{v}_k|$ in the numerator and $\mathbf{h}_k^H\mathbf{v}_m$ in the denominator instead of the squared power gains $|\mathbf{h}_k^H\mathbf{v}_k|^2$ and $|\mathbf{h}_k^H\mathbf{v}_m|^2$ (whereas Algorithm 4 step 2, line 571, contains the squared gains). Using the unsquared denominator is non-real and not invariant under precoder phase rotations, conflicting with line 619.
  3. In Algorithm 3 step 3 (line 523), cluster selection is printed as $\arg\min_n \frac{1}{|\mathcal{G}_n|}\sum_{j \in \mathcal{G}_n} R(\mathbf{I}_k, \mathbf{I}_j)$ before testing whether that average similarity is $\ge \mathrm{th}$ in step 4; selecting the most similar cluster corresponds to $\arg\max_n$.
- **Counterexample and formalization**:
  - In [SemanticBeamforming.lean](Papers/arxiv_2507_20477/SemanticBeamforming.lean), `unsquaredAuxVar_strictly_suboptimal` constructs a $K = 2, N_t = 2$ instance where the unsquared denominator yields $r_0 = 2/3$ instead of $r_0^* = 2/5$ (`optimalAuxVar`) and is strictly suboptimal for $\mathbf{P5}$, while `p5Objective_le_optimalAuxVar` proves global optimality of the squared-denominator update.
  - In [SemanticGrouping.lean](Papers/arxiv_2507_20477/SemanticGrouping.lean), `argmin_avgGroupSimilarity_fails_threshold` shows `arg min` selects an orthogonal cluster ($0 < 4/5$) over an identical-embedding cluster ($1 \ge 4/5$), while `greedySimilarityStep` and `greedySimilarityClusters` formalize the intended `arg max` selection.
  - In [CooperativeTransmission.lean](Papers/arxiv_2507_20477/CooperativeTransmission.lean), `unsquaredWeightedAuxVar_strictly_suboptimal` gives the corresponding weighted $K = 2, N_t = 2$ counterexample (`2/3` vs `2/5`) for Algorithm 4 step 3 while `weightedP5Objective_le_optimalAuxVar` proves optimality of `weightedOptimalAuxVar`; and `unsquaredWeightedSinrDenom_not_phase_invariant` shows the unsquared weighted SINR denominator varies from $3$ to $1$ and $2 + j$ under unit-modulus precoder phase rotations while `weightedUserSinr` (`weightedUserSinr_phase_rotate`) remains invariant.

## Source & Attribution

- **Title**: *Rethinking Multi-User Communication in Semantic Domain: Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising*
- **Author(s)**: Maojun Zhang, Guangxu Zhu, Xiaoming Chen, Kaibin Huang, Zhaoyang Zhang
- **Copyright**: Copyright © 2025 Maojun Zhang, Guangxu Zhu, Xiaoming Chen, Kaibin Huang, Zhaoyang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20477 (`arXiv:2507.20477v1`); arXiv cs.IT / eess.SP / math.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, algebraic decompositions, distributional results, denoising consistency identities, and beamforming/grouping optimization theory in `arXiv:2507.20477v1` (`SGDJSCC_arxiv.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical neural network training (DeepJSCC, CLIP, and DDIM denoising networks) and dataset simulation benchmarks on COCO2017 and VIMEO (Section V) are outside the scope of mathematical formalization. Minor statement and proof discrepancies in the source preprint are documented with compiling Lean counterexamples and repairs in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2507_20477` and are exported by [Papers/arxiv-2507.20477.lean](Papers/arxiv_2507_20477/):

- **[SymbolMapping.lean](Papers/arxiv_2507_20477/SymbolMapping.lean)** (Sections II-A, III-A, Lemma 1 algebra):
  - Index-splitting equivalence `finIndexToSum` (`Fin (2 * N) ≃ Fin N ⊕ Fin N`), permutation transport `permToSum`, reverse-shuffle characterization `abs_sub_perm_eq_zero_iff`, and isometric coordinate shuffling `shuffleFeature` on `EuclideanSpace ℝ (Fin N ⊕ Fin N)`.
  - Shuffle-based real-to-complex symbol mapping `symbolMap`, exact inverse demapping `symbolUnmap`, bundled continuous linear equivalence `symbolEquiv`, linearity, and energy conservation (`norm_sq_symbolMap`, `norm_sq_symbolUnmap`).
  - Cross-user composition `symbolUnmap_symbolMap_cross` (Remark 1), `cross_shuffle_perm_ne_one`, 90-degree rotation block matrix `rot90Matrix`, user-conjugated rotation `userRot90Matrix`, complex multiplication action `symbolUnmap_I_smul`, and orthogonal phase-rotation matrices `userPhaseMatrix`.
- **[GaussianInterference.lean](Papers/arxiv_2507_20477/GaussianInterference.lean)** (Sections II-A, III-B, Lemma 1):
  - Downlink MU-MISO precoding `precodedSignal`, received signal `receivedSignal`, phase-equalized feature recovery `recoveredFeature`, and exact deterministic decomposition `recoveredFeature_decomp`.
  - Distributional invariance under orthogonal phase-rotation matrices (`hasLaw_userPhaseMatrix_multivariateGaussian`) and $N = 1$ non-independence witness (`not_indepFun_cos_sin_userRot90_stdGaussian`, `exists_not_indepFun_cos_sin_userRot90`).
  - Proper complex Gaussian noise demapping under both $\mathcal{CN}(0, 2 \mathbf{I}_N)$ (`hasLaw_symbolUnmap_cexp_properComplexGaussian`, `received_latent_feature_lemma`) and unit-energy $\mathcal{CN}(0, \mathbf{I}_N)$ (`hasLaw_symbolUnmap_cexp_properComplexGaussian_unit`, `received_latent_feature_unit_cn`), plus $N = 1$ separation (`not_hasLaw_symbolUnmap_unit_cn_stdGaussian`) and a non-degenerate $K = 2, N_t = 2, N = 2$ witness (`exists_received_latent_feature_witness`).
- **[DiffusionDenoising.lean](Papers/arxiv_2507_20477/DiffusionDenoising.lean)** (Section III-B.1–3, Algorithm 1):
  - Forward diffusion state `ddimForwardState`, Gaussian law `hasLaw_ddimForwardState`, transition variance identity `ddim_transition_variance_eq`, and marginal consistency `hasLaw_ddim_transition`.
  - Deterministic DDIM reverse step `ddimReverseStep`, grouped algorithmic step `ddimAlgReverseStep`, exact recovery `ddimReverseStep_exact`, and distributional alignment (`hasLaw_ddimReverseStep_noise_term`, `hasLaw_ddimReverseStep`).
  - Mean-squared denoising objectives (`ddimDenoisingMse`, `ddimScheduleDenoisingMse`) and $L^2$-orthogonality optimality (`ddimDenoisingMse_pythagorean`, `ddimDenoisingMse_ge_of_inner_eq_zero`, `ddimScheduleDenoisingMse_ge_of_forall`).
  - Power normalization (`normalizedReceivedFeature`, `normalized_received_feature`), initial-step matching (`stepMatchingGap`, `exists_min_stepMatchingGap`), and end-to-end multi-step denoising recovery from `recoveredFeature` (`ddimAlgReverseChain`, `ddimAlgReverseChain_exact`, `recoveredFeature_ddimAlgReverseChain_exact`).
- **[SemanticUtility.lean](Papers/arxiv_2507_20477/SemanticUtility.lean)** (Sections III-C, IV-A, IV-C):
  - Guarded generalized logistic utility `logisticUtility`, dB conversion equivalence `logisticUtility_db_eq`, rational power-law form `logisticUtility_eq_rpow_div`, and monotonicity (`logisticUtility_strictMono`, `logisticUtility_mono_nonneg`).
  - Downlink SINR `userSinr`, power-absorbed SINR `equivSinr`, scale/phase invariance (`equivSinr_smul`, `userSinr_phase_rotate`, `equivSinr_phase_rotate`), and `P1`–`P2` equivalence (`p2_maximizer_solves_p1`).
  - Piecewise MM fractional surrogate `mmSurrogate`, tangent tightness `mmSurrogate_self`, global lower bound `mmSurrogate_le_logisticUtility`, and $e > 1$ sign-reversal counterexample `mmSurrogate_gt_logisticUtility_counterexample`.
  - Embedding cosine similarity `cosineSimilarity`, Cauchy–Schwarz bound `abs_cosineSimilarity_le_one`, `cosineSimilarity_self`, `cosineSimilarity_symm`, and group-aware semantic interference weights (`semanticInterferenceWeight`, `semanticInterferenceWeight_bounds`, `semanticInterferenceWeight_symm`).
- **[SemanticBeamforming.lean](Papers/arxiv_2507_20477/SemanticBeamforming.lean)** (Section III-C, Algorithm 2):
  - Quadratic fractional transform (`quadraticTransform_le`, `complexQuadraticTransform_le`), `P4`–`P5` equivalence (`p4_p5_equivalence`), global optimality of `optimalAuxVar` (`p5Objective_le_optimalAuxVar`), and unsquared auxiliary-denominator counterexample (`unsquaredAuxVar_strictly_suboptimal`).
  - Hermitian positive definiteness (`beamformingMatrix_posDef`), closed-form update optimality (`p5Objective_le_beamformingUpdate`), one-step MM-QT monotone ascent (`mm_qt_step_monotone`), and $K = 2, N_t = 2, e = 2$ witness (`exists_beamforming_iteration_witness`).
- **[SemanticGrouping.lean](Papers/arxiv_2507_20477/SemanticGrouping.lean)** (Section IV-B, Algorithm 3):
  - Cluster similarity `avgGroupSimilarity`, `arg min` selection counterexample `argmin_avgGroupSimilarity_fails_threshold`, Stage 1 greedy similarity-threshold clustering (`greedySimilarityStep`, `greedySimilarityClusters`, `greedySimilarityClusters_nonempty`, `greedySimilarityClusters_pairwiseDisjoint`, `greedySimilarityClusters_biUnion`, `greedySimilarityClusters_witness`).
  - At-most-pair partitions `IsAtMostPairPartition`, intra-subgroup channel gain `pairPartitionChannelGain`, optimal partition existence `exists_max_pairPartitionChannelGain`, and end-to-end two-stage grouping (`refineClusterSubgroups`, `twoStageUserGrouping`, `twoStageUserGrouping_spec`).
- **[CooperativeTransmission.lean](Papers/arxiv_2507_20477/CooperativeTransmission.lean)** (Section IV-C, Algorithm 4):
  - Semantics-weighted SINR (`weightedUserSinr`, `weightedEquivSinr`), `P1`–`P2` optimality (`weighted_p2_maximizer_solves_p1`), unsquared SINR denominator counterexample (`unsquaredWeightedSinrDenom_not_phase_invariant`), weighted quadratic transform (`weightedP5Objective`, `weightedOptimalAuxVar`, `unsquaredWeightedAuxVar_strictly_suboptimal`), Hermitian CoMP update optimality (`weightedBeamformingMatrix_posDef`, `weightedP5Objective_le_update`), one-step ascent (`weighted_mm_qt_step_monotone`), and $K = 2, N_t = 2$ witness (`exists_weighted_beamforming_witness`).
  - Two-user CoMP pairwise phase alignment (`compPairGainMatrix`, `comp_two_user_phase_alignment`, `compPairGainMatrix_phase_aligned`, `comp_two_user_arg_eq`), shared-shuffle I/Q crosstalk-free recovery (`cooperative_same_shuffle_aligned_recovery`), complex witness (`mrt_two_user_phase_alignment_witness`), and three-user simultaneous alignment obstruction (`not_exists_comp_three_user_phase_alignment`).
