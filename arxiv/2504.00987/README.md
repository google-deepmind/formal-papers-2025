# Formalization of arXiv:2504.00987

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New Improvements in Solving Large LABS Instances Using Massively Parallelizable Memetic Tabu Search*
- **Author(s)**: Zhiwei Zhang, Jiayu Shen, Niraj Kumar, Marco Pistoia
- **Copyright**: Copyright © 2025 Zhiwei Zhang, Jiayu Shen, Niraj Kumar, Marco Pistoia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00987v2 (`arXiv:2504.00987v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This Lean 4 (`v4.36.0`) package formalizes the mathematical foundation, incremental algorithm
correctness, memory-budget analysis, skew-symmetry deviation theory, and exact Table 1 sequence
certificates of Zhiwei Zhang, Jiayu Shen, Niraj Kumar, and Marco Pistoia, *New Improvements in
Solving Large LABS Instances Using Massively Parallelizable Memetic Tabu Search*
(`arXiv:2504.00987`).

All core LABS sequence definitions build directly on the canonical carriers in
`PaperLib.InformationTheory.Coding.AperiodicAutocorrelation` (`CodingTheory.IsBinarySeq`,
`CodingTheory.aperiodicAutocorr`, `CodingTheory.sidelobeEnergy`, `CodingTheory.golayMeritFactor`,
`CodingTheory.IsSkewSymmetricSeq`, `CodingTheory.seqNeg`, `CodingTheory.seqRev`,
`CodingTheory.seqAltNeg`, `CodingTheory.labsSymmetryGroup`, and `CodingTheory.barkerFiveSeq`).

Experimental GPU wall-clock measurements, hardware throughput benchmarks, and empirical scaling
fits in Section 5 (Table 2 and Figures 1, 3–6) are empirical observations rather than deductive
theorems and are outside formal proof scope; every deductive mathematical claim, algorithmic
invariant, memory bound, and Table 1 numerical sequence certificate in `arXiv:2504.00987` is
proved unconditionally inside Lean's kernel.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2504_00987` | Package root re-exporting all five submodules |
| `Papers.arxiv_2504_00987.Defs` | LABS energy/merit-factor equivalence, bit flips, local optima, 4-element & 8-element symmetry groups, search-space sizes, spin-Hamiltonian decomposition |
| `Papers.arxiv_2504_00987.DataStructures` | Upper-triangular `tableC` & `vectorC`, $O(N)$ flip evaluation & update correctness, exact $N-1$ entry updates, bit-vector memory bounds, tabu & GPU memetic soundness |
| `Papers.arxiv_2504_00987.SkewDeviation` | Non-skew pair count (Eq. (5)), Appendix A operator reachability equivalence, odd/even skew-symmetry deviations (Eq. (9)), Insertion–Deletion Duality Theorem |
| `Papers.arxiv_2504_00987.FastCert` | Kernel-verified $O(N^2)$ `List Bool` reflection evaluators for energy, odd/even skew-symmetry deviation, and exhaustive skew-symmetric lower bounds |
| `Papers.arxiv_2504_00987.TableCertificates` | Exact kernel-verified certificates for all 17 Table 1 sequences, $N=92$ symmetry separation, Table 1 vs Eq. (9) discrepancy witnesses, and odd $N=19$ skew-symmetry sub-optimality |

## Correspondence with Source Paper

| Source (`main.tex`) | Mathematical Content | Lean Declaration(s) (`namespace Papers.arxiv_2504_00987`) |
| :--- | :--- | :--- |
| Sec. 2, Eqs. (1)–(4) | Binary sequence, autocorrelation $C_k$, energy $E_N$, merit factor $\mathcal{F}_N$, equivalence of minimizing $E_N$ and maximizing $\mathcal{F}_N$ | `IsBinarySeq`, `aperiodicAutocorr`, `sidelobeEnergy`, `golayMeritFactor`, `sidelobeEnergy_le_iff_golayMeritFactor_le`, `sidelobeEnergy_lt_iff_golayMeritFactor_lt`, `isMinOn_energy_iff_isMaxOn_meritFactor` |
| Sec. 2, Fig. 2 | 1-bit flip neighborhood & local optima; Barker-5 local optimum | `flipBit`, `IsLocalOptimum`, `isLocalOptimum_iff_energy`, `isLocalOptimum_barkerFiveSeq` |
| Sec. 2.1 | 2-body and 4-body spin Hamiltonian decomposition & exact interaction counts ($\lfloor N/2 \rfloor \lfloor (N-1)/2 \rfloor$, $\binom{N}{3}$) | `aperiodicAutocorr_sq_spin_decomposition`, `sum_sub_eq_choose_two`, `sum_quadratic_interaction_count`, `sum_choose_two_sub_eq_choose_three`, `quartic_indices_pairwise_distinct`, `sidelobeEnergy_spin_decomposition` |
| Sec. 2.2 | Complementation & reversal invariance, 4-element symmetry group, $2^{N-1}$ symmetry-broken space | `complementation_invariance`, `reversal_invariance`, `complementationReversalGroup`, `card_complementationReversalGroup`, `sidelobeEnergy_complementationReversalGroup`, `card_binarySeq`, `card_binarySeq_first_eq_one`, `exists_first_eq_one_energy_eq` |
| Sec. 2.3 | Skew-symmetry definition, vanishing odd lags, $2^{(N+1)/2}$ search space, sub-optimality of skew-symmetric restriction | `IsSkewSymmetricSeq`, `skewSymmetric_odd_autocorr_eq_zero`, `card_skewSymmetricBinarySeq`, `all_skewSymmetric_len19_energy_ge_33`, `no_skewSymmetric_optimal_len19` |
| Sec. 3.3, `combinedTable` | Upper-triangular table `tableC` ($\binom{N}{2}$ entries), vector `vectorC`, $O(N)$ flip evaluation & table update, exact $N-1$ modified entries | `TriIndex`, `card_triIndex`, `tableC`, `tableC_isBinary`, `vectorC_eq_aperiodicAutocorr`, `energyFromVectorC_eq_sidelobeEnergy`, `updateTableC_eq_tableC_flipBit`, `flipVectorC_eq_vectorC_flipBit`, `flipEnergyFromTable_eq_sidelobeEnergy_flipBit`, `card_affected_triIndex` |
| Sec. 3.3 | Bit-vector 8x reduction, upper-triangular $\binom{N}{2}$ savings, 5 KB shared-memory bound ($K=100, N \le 187$) | `packedBinaryTableBits`, `bitVector_eightfold_reduction`, `triangular_tableC_saves_choose_two`, `packed_binary_tables_fit_5kb` |
| Algs. 1–4, Secs. 3.1–3.2 | Tabu search invariants & soundness, thread-parallel flip-evaluation equivalence, GPU memetic search & GLF soundness, non-degenerate witnesses | `TabuState`, `TabuInvariant`, `isGreedyAdmissibleMove_iff_true_energy`, `tabuStep_preserves_invariant`, `tabuStep_best_energy_le`, `tabuSearch_sound`, `threadParallel_min_energy_eq_sequential`, `MemeticGPUState`, `MemeticGPUInvariant`, `memeticGPUBlockStep_preserves_invariant`, `glf_sound`, `tabuInvariant_barkerFive_witness`, `memeticGPUInvariant_barkerFive_witness` |
| Sec. 5.4, Eq. (5) | Non-skew-symmetric pair count $n_{\text{non-skew}}(S)$ and its half-absolute-sum formula | `nonSkewCount`, `nonSkewCount_eq_card`, `nonSkewCount_eq_half_sum_abs`, `nonSkewCount_le`, `nonSkewCount_eq_zero_iff`, `nonSkewCount_seqNeg`, `nonSkewCount_seqRev`, `nonSkewCount_seqAltNeg` |
| App. A, Eqs. (6)–(9) | Equivalence of `{appendFront, appendBack, deleteFront, deleteBack, Rot}` vs `{Ins, Del, Rot}`; odd/even skew-symmetry deviations & Insertion–Deletion Duality | `listIns_eq_rot_appendBack_rot`, `listDel_eq_rot_deleteFront_rot`, `endRotReachable_iff_insDelRotReachable`, `oddSkewDeviation`, `evenDelSkewDeviation`, `evenInsSkewDeviation`, `evenSkewDeviation`, `evenInsSkewDeviation_eq_evenDelSkewDeviation_seqAltNeg`, `evenSkewDeviation_seqAltNeg`, `evenSkewDeviation_seqNeg`, `evenSkewDeviation_seqRot` |
| Sec. 5.2, Table 1 (`tab:labs_results`), Fig. 1 | Exact binary decoding, zero hex padding, exact energies (`New E < Old E`), merit factors in $(8.36, 9.08)$, exact deviations, $d(S) \ge 9$, $N=92$ pair symmetry | `table1_hex_padding_all_zero`, `table1_energy_92a`–`table1_energy_119`, `table1_meritFactor_range`, `seq92b_eq_seqAltNeg_seq92a`, `seq92a_seq92b_labsSymmetryGroup_equiv`, `seq92a_seq92b_not_complementationReversal_equiv`, `table1_dev_99`–`table1_dev_119`, `table1_dev_92a`–`table1_dev_120`, `table1_eq9_strict_discrepancies`, `table1_all_deviation_ge_nine` |

## Formalization Notes

1. **Even-length skew-symmetry deviation $d(S)$ in Table 1 vs Eq. (9) (`main.tex:344-355, 494`, `arXiv:2504.00987`)**:
   Equation (9) defines $d(S)$ for an even-length binary sequence $S$ as the minimum of
   $n_{\text{non-skew}}$ over both single-bit insertions and single-bit deletions after cyclic
   rotation (`evenSkewDeviation = min(evenInsSkewDeviation, evenDelSkewDeviation)`). Kernel
   verification of all 12 even-length sequences in Table 1 (`tab:labs_results`) shows that the
   published `d(S)` column equals the deletion-only branch `evenDelSkewDeviation` on all 12 rows
   (`12, 9, 13, 12, 14, 14, 16, 13, 15, 14, 15, 18`), whereas the full Eq. (9) value
   `evenSkewDeviation` is strictly smaller on five rows (`table1_eq9_strict_discrepancies`):
   - $N = 92$ (row 1, `seq92a`): `evenSkewDeviation = 9 < 12` (`table1_dev_92a`),
   - $N = 98$ (`seq98`): `evenSkewDeviation = 12 < 13` (`table1_dev_98`),
   - $N = 106$ (`seq106`): `evenSkewDeviation = 9 < 14` (`table1_dev_106`),
   - $N = 110$ (`seq110`): `evenSkewDeviation = 15 < 16` (`table1_dev_110`),
   - $N = 120$ (`seq120`): `evenSkewDeviation = 17 < 18` (`table1_dev_120`).

   The Insertion–Deletion Duality Theorem
   (`evenInsSkewDeviation_eq_evenDelSkewDeviation_seqAltNeg`) explains this algebraically:
   for every even-length binary sequence $S$, `evenInsSkewDeviation S = evenDelSkewDeviation (seqAltNeg S)`,
   so full Eq. (9) is invariant under alternating negation (`evenSkewDeviation_seqAltNeg`).
   Crucially, the paper's qualitative conclusion that every discovered sequence has large
   deviation $d(S) \ge 9$ remains completely true under the exact Eq. (9) definition across all
   17 sequences (`table1_all_deviation_ge_nine`).

2. **Odd-length domain of $d(S)$ (`main.tex:359-363, 452-454`, `arXiv:2504.00987`)**:
   Section 5.4 remarks that $d(S)$ applies to both odd and even lengths, while Eq. (5) defines
   $n_{\text{non-skew}}$ only for odd length $2n - 1$ (so applying a single `Ins` or `Del` to an
   odd-length sequence produces an even-length sequence outside Eq. (5)'s domain). On all five
   odd-length Table 1 rows ($N \in \{99, 107, 109, 113, 119\}$), the published values
   (`15, 17, 17, 19, 20`) match the zero-edit rotational deviation
   $d_{\text{odd}}(S) = \min_r n_{\text{non-skew}}(\mathrm{Rot}(S; r))$ verbatim
   (`table1_dev_99`–`table1_dev_119`).

3. **Symmetry status of the two $N = 92$ sequences (`main.tex:156-161, 344-345, 367`, `arXiv:2504.00987`)**:
   Table 1 lists two $N = 92$ sequences (`seq92a` and `seq92b`) described as non-equivalent under
   the symmetries considered in the paper. Section 2.2 explicitly defines the 4-element group
   generated by complementation and reversal (`complementationReversalGroup 92`), and
   `seq92a_seq92b_not_complementationReversal_equiv` confirms that `seq92a` and `seq92b` are
   indeed in distinct orbits of that 4-element group. Under the full 8-element LABS symmetry
   group (`labsSymmetryGroup 92`, which also includes alternating negation $s_i \mapsto (-1)^i s_i$),
   `seq92b = seqAltNeg seq92a` (`seq92b_eq_seqAltNeg_seq92a`, `seq92a_seq92b_labsSymmetryGroup_equiv`).
