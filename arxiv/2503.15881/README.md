# Using Data Redundancy Techniques to Detect and Correct Errors in Logical Data (`arXiv:2503.15881`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical models, algorithms, equations (1)–(8), and
numerical tables (Tables 1–4) from Sharuvan and Abdul Hadee, *Using Data Redundancy Techniques to
Detect and Correct Errors in Logical Data* (`arXiv:2503.15881`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Using Data Redundancy Techniques to Detect and Correct Errors in Logical Data*
- **Author(s)**: Ahmed Sharuvan, Ahmed Naufal Abdul Hadee
- **Copyright**: Copyright © 2025 Ahmed Sharuvan, Ahmed Naufal Abdul Hadee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15881 (`arXiv:2503.15881v1`); DOI: https://doi.org/10.1109/ICEST65883.2025.11428699
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Module Overview

All mathematical definitions, equations, algorithmic recovery guarantees, and theoretical table
calculations from Sections II–IV of `paper.md` are formalized in
`namespace Papers.arxiv_2503_15881` and re-exported by `Papers/arxiv_2503_15881.lean`. Section V
(`paper.md` lines 411–503) describes randomized Go benchmarks (Tables 5–6) and manual disk/download
simulations in VirtualBox, which are empirical experiments rather than mathematical claims.

| Module | Coverage |
| :--- | :--- |
| `Papers/arxiv_2503_15881/RaidMTTF.lean` | Section III.A RAID MTTF equations (1)–(3), exponential-minimum proof of Equation (1), monotonicity, RAID/RAID-6 comparisons, and 4-disk product-space witness. |
| `Papers/arxiv_2503_15881/Fletcher16.lean` | Section IV.A–B modulus-255 Fletcher-16 checksum, closed-form weighted sums modulo `255`, 1-bit and 2-bit error detection up to `255` bytes, `0x00 ↔ 0xFF` collision, and exact 256-byte two-bit sharpness counterexample. |
| `Papers/arxiv_2503_15881/RedundancyScheme.lean` | Sections II, III.B, IV.A–B: Reed–Solomon MDS reconstruction (`n` of `n + m` blocks), blob/checksum partitioning, Table 3 redundant data sizes, Table 4 big-endian 11-byte header, XOR parity syndrome/cancellation/single-block recovery, Algorithm 1–2 combination-search recovery with two-phase deferral, unconditional Fletcher-16 2-bit recovery, and 5-block × 64-byte non-vacuity witness. |
| `Papers/arxiv_2503_15881/ReliabilityModel.lean` | Section IV.A collision and reliability equations (4)–(8), exact birthday-problem derivation of Equation (6), without-replacement comparison, Bonferroni lower bound for Equation (7), monotonicity, exact verification of Table 1, and `< 5 × 10⁻⁸` verification of all 8 rows of Table 2 plus the 51% / 11.6% trade-off claim. |

## Paper-to-Lean Correspondence

| Source item (`paper.md`) | Lean declaration (`Papers.arxiv_2503_15881.*`) |
| :--- | :--- |
| §II (line 37) Parchive / MDS `n`-of-`(n+m)` reconstruction | `parchive_reedSolomon_unique_from_any_n_blocks` |
| §III.A Eq. (1) (lines 41–47) Disk array MTTF | `mttfDiskArray`, `hasLaw_diskArrayLifetime`, `integral_diskArrayLifetime_eq_mttfDiskArray`, `mttfDiskArray_strictAnti`, `raidMTTF_nonvacuity` |
| §III.A Eq. (2) (lines 50–53) Single-check RAID MTTF | `mttfRaid`, `mttfRaid_singleGroup`, `mttfRaid_gt_mttfDiskArray` |
| §III.A Eq. (3) (lines 94–99) RAID level 6 MTTF | `mttfRaid6`, `mttfRaid6_gt_mttfRaid` |
| §III.B (lines 107–109) XOR parity detection, 2-bit cancellation, non-identifiability, single-block recovery | `xorParity`, `xorParity_add`, `mem_parityErrorMask_iff_odd`, `single_bit_error_detected_by_xorParity`, `two_bit_same_index_undetected_by_xorParity`, `xorParity_nonidentifiable_of_two_blocks`, `single_block_xor_recovery` |
| §III.B (line 113) Combination set size `2 ^ n - 1` | `nonemptySubsets`, `card_nonemptySubsets`, `orderedCombs`, `orderedCombs_pairwise_card_ge` |
| §IV.A (lines 119–122, 155–157) Partitioning & redundant bits | `parityBlockLen`, `parityBlockLen_bounds`, `checksumBlockCount`, `lastChecksumBlockLen`, `lastChecksumBlockLen_spec`, `redundantDataBits` |
| §IV.A–B (lines 126, 132, 259) Fletcher-16 mod 255 & 256B threshold | `fletcher16`, `fletcher16Fixed`, `fletcher16_range_bound`, `fletcher16Fixed_detects_single_byte`, `fletcher16Fixed_detects_single_bit`, `fletcher16Fixed_detects_two_bits`, `fletcher16Fixed_two_bit_collision_at_256`, `fletcher16Fixed_zero_ff_collision` |
| §IV.A Eq. (4) & Table 1 (lines 129–148) Checksum collision | `checksumCollisionSingle`, `uniform_checksum_collision_exact`, `uniform_checksum_collision_le_eq4`, `checksumCollisionSingle_lt_one_iff`, `checksumCollisionSingle_gt_one_of_lt`, `table1_checksum_collision` |
| §IV.A Eq. (5) (line 169) Multi-block checksum collision | `checksumCollisionProb`, `checksumCollisionProb_nonneg`, `checksumCollisionProb_eq_mul_single`, `checksumCollisionProb_mono_p`, `checksumCollisionProb_anti_c`, `checksumCollisionProb_anti_q` |
| §IV.A Eq. (6) (line 175) Parity collision probability | `parityCollisionProb`, `iid_uniform_parity_collision_eq`, `one_sub_exp_neg_le_parityCollisionProb`, `parityCollisionProb_le_one_sub_exp_neg`, `parityCollisionProb_eq_one_of_gt`, `noParityCollision_withoutRepl_ge` |
| §IV.A Eqs. (7)–(8) & Table 2 (lines 181–202) Recovery reliability | `recoveryReliability`, `recoveryReliability_eq_eq8`, `bonferroni_recovery_lower_bound`, `recoveryReliability_mono_q`, `recoveryReliability_mono_c`, `recoveryReliability_mono_d`, `recoveryReliability_anti_p`, `table2_reliability_predictions`, `fiftyone_percent_reliability_at_eleven_point_six_redundancy` |
| §IV.A Table 3 (lines 212–225) Redundant data sizes | `table3_redundantDataBits` |
| §IV.B Table 4 (lines 236–245) Regen 11-byte header | `regenHeaderBytes`, `regenHeaderBytes_length` |
| §IV.B Alg. 1–2 (lines 159–164, 261–408) Generate & Regenerate | `generateSliceRedundancy`, `recoverBlock`, `recoverSlice`, `recoverSlice_generateRedundancy_of_no_error`, `recoverSlice_exact_of_no_collision`, `parity_collision_unreachable`, `recoverSlice_unchanged_of_failed_block`, `recoverSlice_fletcher16_exact_of_card_le_two`, `recoverSlice_two_blocks_nonvacuity` |

## Upstream Declarations Reused

- **Mathlib**: `ProbabilityTheory.expMeasure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.iIndepFun_pi`, `Real.log_two_gt_d9`, `Real.log_two_lt_d9`, `Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`, `hammingNorm`.
- **TauCeti**: `TauCeti.Probability.hasLaw_min_iid_expMeasure`, `TauCeti.Probability.integral_id_expMeasure`.
- **Cslib & CslibFrontier**: `Cslib.BitString`, `Cslib.parity`, `Cslib.parityOn`, `Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`, `Cslib.Crypto.natToFixedBytesBE`, `Cslib.Code.reedSolomon`, `Cslib.Code.le_hammingNorm_of_mem_reedSolomon`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.iid_uniformOfFintype_injective`, `Cslib.Probability.PMF.one_sub_exp_neg_le_iid_not_injective`, `Cslib.Probability.PMF.iid_uniformOfFintype_not_injective_le_one_sub_exp_neg`, `Nat.cast_descFactorial_div_pow`.

## Formalization Notes

1. **Equations (4) and (5) as union upper bounds (`paper.md` lines 129, 169)**: The text refers to
   `w = (2 ^ n - 1) / 2 ^ q` (Equation 4) and `((2 ^ (n * p / c) - 1) / 2 ^ q) * n` (Equation 5) as
   collision probabilities. As verified in `uniform_checksum_collision_exact`,
   `uniform_checksum_collision_le_eq4`, `checksumCollisionSingle_lt_one_iff`, and
   `checksumCollisionSingle_gt_one_of_lt`, under `2 ^ n - 1` independent uniform `q`-bit checksum
   trials the exact collision probability is `1 - (1 - 2 ^ (-q)) ^ (2 ^ n - 1)`, for which Equation
   (4) is an exact union upper bound (expected collision count) that satisfies `w(n, q) < 1` iff
   `n ≤ q` and strictly exceeds `1` whenever `0 < q < n`. All rows of Table 1 lie in the regime
   `n < q` where `w(n, q) < 1`.
2. **Equation (6) with vs. without replacement (`paper.md` line 175)**: As proved in
   `iid_uniform_parity_collision_eq`, Equation (6) is exact when `n` error bit offsets are drawn
   independently and uniformly with replacement from `Fin (d / p)`. When `n` distinct bit errors are
   sampled without replacement from the `d = p * M` bits of the archive,
   `noParityCollision_withoutRepl_ge` shows that the true no-parity-collision probability is at
   least `∏_{i=0}^{n-1} (1 - i / M)`, so Equation (6) is a conservative upper bound.
3. **Equation (7) as a Bonferroni lower bound (`paper.md` line 181)**: On any probability space,
   `bonferroni_recovery_lower_bound` proves `1 - μ.real A - μ.real B ≤ μ.real (A ∪ B)ᶜ`, with exact
   equality iff the checksum-collision event `A` and parity-collision event `B` have zero overlap
   `μ.real (A ∩ B) = 0`.
4. **Pseudocode typographical conventions in Algorithms 1 and 2 (`paper.md` lines 285, 287, 341,
   380, 385)**: The printed pseudocode contains minor OCR/typographical slips (`offset ← pbl + j * cbl`
   for `i * pbl + j * cbl` and `ca - 1` for `cb - 1` in Algorithm 1; `cbs` for `cb`, `cbbuff` for
   `cbb`, and `cbcbuff` vs. `cbcbuff[:lcbl]` in Algorithm 2). The formalization follows the
   unambiguous prose specification (`paper.md` lines 155–162, 257, 315–317).
