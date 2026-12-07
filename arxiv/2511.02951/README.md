# List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sheida Rabeti and Hessam Mahdavifar,
*List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes*,
`arXiv:2511.02951v1` (2025).

## Source & Attribution

- **Title**: *List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes*
- **Author(s)**: Sheida Rabeti, Hessam Mahdavifar
- **Copyright**: Copyright © 2025 Sheida Rabeti, Hessam Mahdavifar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02951 (`arXiv:2511.02951v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal mathematical definitions, propositions, lemmas, and structural algorithmic
specifications in `arXiv:2511.02951v1` are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). For all 19 concrete Table I Univariate Bicycle (UB)
codes, the formalization verifies CSS orthogonality (`IsCSSPair`), exact logical dimension $k$
(`cssDim`), and check-regularity $w$ (`IsCheckRegular`, noting that Row 19 has check weight
$w = 6$ rather than the printed $8$). Table I minimum distances $d$ (obtained in the paper by
exhaustive search or linear programming, though `cssMinDistance` is formally defined in
`StabilizerCSS.lean`), printed Table I code rates $R$, empirical Monte Carlo frame-error-rate
simulation curves in Section V (Figures 2–3), and decoder runtime benchmarks in Table II are not
verified in Lean. Analytical quantities from Section V—the $1.4|V_c|$ row bound for extended
parity-check matrices in Section V.B and the depolarizing-to-$X$ noise probability relation
$p = 2q/3$ in Section V.C—are formalized and proved.

## Section-to-Module Mapping

| Paper Section / Result | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| **Section II.A**: Quantum Stabilizer Subspace Eq. (1) & Pauli Strings | [`StabilizerCSS.lean`](Papers/arxiv_2511_02951/StabilizerCSS.lean) | `stabilizerSubspace`, `mem_stabilizerSubspace_iff`, `pauliXString`, `pauliZString`, `pauliXString_commute_pauliZString_iff` |
| **Section II.A**: CSS Parity-Check Matrix, Orthogonality, Dimension & Distance | [`StabilizerCSS.lean`](Papers/arxiv_2511_02951/StabilizerCSS.lean) | `cssParityCheckMatrix`, `IsCSSPair`, `isCSSPair_iff_generatedBy_right_le_checkedBy`, `isCSSPair_zmod2_iff_pauli_commute`, `cssDim`, `cssDim_eq_finrank_quotient_of_isCSSPair`, `cssDim_add_ranks_of_isCSSPair`, `cssMinDistanceX`, `cssMinDistanceZ`, `cssMinDistance` |
| **Section II.B**: Tanner Graphs & Belief Propagation Message Passing Eqs. (2)–(3) | [`TannerSubtree.lean`](Papers/arxiv_2511_02951/TannerSubtree.lean) | `tannerGraph`, `checkNeighbors`, `varNeighbors`, `IsCheckRegular`, `channelLLR`, `bpCheckToVar`, `bpVarToCheck`, `bpPosteriorLLR`, `bpHardDecision`, `SatisfiesSyndrome` |
| **Section II.C**: Circulant Polynomial Algebra, Generalized Bicycle Codes Eq. (4) & **Proposition 1** | [`StabilizerCSS.lean`](Papers/arxiv_2511_02951/StabilizerCSS.lean) | `cyclicPermMatrix`, `polyCirculant`, `rank_polyCirculant`, `gbHX`, `gbHZ`, `gbHX_mul_transpose_gbHZ`, `isCSSPair_gbHX_gbHZ_of_commute`, `isCSSPair_polyCirculant_gbHX_gbHZ`, `gbGcdPoly`, `rank_gbHX_polyCirculant`, `rank_gbHZ_polyCirculant`, `gbDim_eq_two_mul_natDegree_gcd`, `gbDim_circulant_eq_two_mul_natDegree_gcd` |
| **Section III.A**: Redundant Subtree Parity-Check Extension Eq. (5) & **Lemma 2** (Eqs. (6)–(7)) | [`TannerSubtree.lean`](Papers/arxiv_2511_02951/TannerSubtree.lean) | `subtreeSubmatrix`, `extendedParityCheck`, `extendedSyndrome`, `satisfiesSyndrome_extendedParityCheck_iff`, `checkedBy_extendedParityCheck`, `generatedBy_extendedParityCheck`, `rank_extendedParityCheck`, `IsCheckSubtree`, `coveredVars`, `card_coveredVars_of_isCheckSubtree`, `subtree_size_bound_nat`, `subtree_size_bound_real`, `subtree_size_bound_gb_weight_six`, `extendedParityCheck_rows_bound_gb_weight_six`, `subtree_size_bound_of_acyclic_incidence`, `IsMaximalCheckSubtree` |
| **Section III.B & V.B**: **Algorithm 1**, **Algorithm 2**, Remarks 1–2 & Frequency-Weighted Scoring (FWS) | [`TannerSubtree.lean`](Papers/arxiv_2511_02951/TannerSubtree.lean) | `mbbpCandidateList`, `candidateFreq`, `fwsScore`, `fwsScore_pos_iff_mem`, `fwsScore_le_of_freq_le`, `fwsScore_lt_of_hammingNorm_lt`, `fwsDecision`, `fwsDecision_mem`, `fwsScore_le_fwsScore_fwsDecision`, `mbbpDecode`, `mbbpDecode_satisfiesSyndrome`, `ReachesStoppingThreshold` |
| **Section IV**: **Proposition 3** Frobenius Identity (Eq. (8)), Weight Preservation & Modular Check-Regularity | [`UnivariateBicycle.lean`](Papers/arxiv_2511_02951/UnivariateBicycle.lean) | `frobenius_sum_pow_prime_pow`, `frobenius_fin_sum_pow`, `binary_poly_eq_sum_support_X_pow`, `frobenius_binary_poly_pow`, `polyHammingWeight`, `polyHammingWeight_pow_two_pow`, `isCheckRegular_gbHX_circulant`, `isCheckRegular_gbHZ_circulant`, `polyHammingWeight_ubPolyBMod_of_injOn`, `isCheckRegular_ubHX`, `isCheckRegular_ubHZ`, `isCheckRegular_ubHX_of_odd`, `isCheckRegular_ubHZ_of_odd`, `isCheckRegular_ubHX_of_mul_lt`, `isCheckRegular_ubHZ_of_mul_lt`, `ubPolyBMod_counterexample_six` |
| **Section IV**: Univariate Bicycle (UB) Codes, Dimension Theorem & **Algorithm 3** Search-Space Reduction | [`UnivariateBicycle.lean`](Papers/arxiv_2511_02951/UnivariateBicycle.lean) | `ubPolyB`, `ubPolyBMod`, `ubMatrixA`, `ubMatrixB`, `polyCirculant_ubPolyBMod`, `ubMatrixB_eq_pow`, `ubHX`, `ubHZ`, `isCSSPair_ubHX_ubHZ`, `natDegree_gbGcdPoly_ub`, `ubDim_eq_two_mul_natDegree_gcd`, `ubDim_indep_of_exponent`, `ubDim_of_monic_dvd_X_pow_sub_one`, `ubSearchFilter`, `ubSearchFilter_iff_one_lt_natDegree_gcd`, `ubSearchCandidateCount_eq_choose`, `gbSearchCandidateCount_eq_sq` |
| **Section IV (Table I) & Section V.C**: All 19 Concrete UB Code Verifications & Depolarizing-to-$X$ Noise Probability | [`UnivariateBicycle.lean`](Papers/arxiv_2511_02951/UnivariateBicycle.lean) | `ubDim_table1_132_8`, `isCheckRegular_table1_132_8`, `ubDim_table1_140_16`, `isCheckRegular_table1_140_16`, `ubDim_table1_180_12`, `isCheckRegular_table1_180_12`, `ubDim_table1_180_14`, `isCheckRegular_table1_180_14`, `ubDim_table1_180_16`, `isCheckRegular_table1_180_16`, `ubCode_table1_124_12`, `ubCode_table1_124_14`, `ubCode_table1_126_14`, `ubCode_table1_126_12_l4`, `ubCode_table1_126_12_l2`, `ubCode_table1_126_12_w6`, `ubCode_table1_144_14`, `ubCode_table1_146_20a`, `ubCode_table1_146_20b`, `ubCode_table1_168_16`, `ubCode_table1_168_18`, `ubCode_table1_178_24`, `ubCode_table1_312_14`, `ubCode_table1_560_24`, `not_isCheckRegular_table1_560_8`, `depolarizingToXErrorProb`, `depolarizingToXErrorProb_mem_Ioo` |

## Formalization Notes

- **Section IV modular check-weight hypothesis**: While Frobenius powering $a(x) \mapsto a(x)^{2^\ell}$ preserves Hamming weight unconditionally in unreduced $\mathbb{F}_2[x]$ (`polyHammingWeight_pow_two_pow`), reducing $b(x) = a(x)^{2^\ell} \bmod (x^n - 1)$ preserves row check weight $w = 2\,w_H(a)$ in `ubHX n a ℓ` and `ubHZ n a ℓ` precisely under $\deg a < n$ and injectivity of the modular exponent map $i \mapsto (i \cdot 2^\ell) \bmod n$ on $\mathrm{supp}(a)$ (`polyHammingWeight_ubPolyBMod_of_injOn`, `isCheckRegular_ubHX`, `isCheckRegular_ubHZ`). Sufficient conditions include odd $n$ (`isCheckRegular_ubHX_of_odd`, `isCheckRegular_ubHZ_of_odd`) and $2^\ell \deg a < n$ (`isCheckRegular_ubHX_of_mul_lt`, `isCheckRegular_ubHZ_of_mul_lt`). For even $n$ with collisions, modular reduction can decrease weight: `ubPolyBMod_counterexample_six` exhibits $n = 6$, $a(x) = 1 + x^3$, $\ell = 1$, where $a(x)^2 = 1 + x^6 \equiv 0 \pmod{x^6 - 1}$ and `ubHX 6 a 1` fails to be check-regular of weight $2 w_H(a) = 4$.
- **Table I Row 19 check weight (`[[560, 24, <= 8]]`)**: Table I prints $a(x) = x^{12} + x^4 + 1$, $\ell = 2$, $R = 0.044$, and $w = 8$. Because $w_H(a) = 3$ and $2^2 \cdot 12 < 280$, the actual check weight of both $H_X$ and $H_Z$ is $w = 2 w_H(a) = 6$, not $8$ (`ubCode_table1_560_24` and `not_isCheckRegular_table1_560_8`), and the exact rate is $24/560 \approx 0.0429$.

