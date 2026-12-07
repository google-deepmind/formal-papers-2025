# Chunking Attacks on File Backup Services using Content-Defined Chunking (`arXiv:2504.02095`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Chunking Attacks on File Backup Services using Content-Defined Chunking*
- **Author(s)**: Boris Alexeev, Colin Percival, Yan X Zhang
- **Copyright**: Copyright © 2025 Boris Alexeev, Colin Percival, Yan X Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02095 (`arXiv:2504.02095v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical models, parameter-extraction attacks (Attacks 1–6),
post-parameterization attacks and case studies (Examples 1–4, Table 1, Attack 7), and the
Appendix A.4 deduplication oracle from *Chunking Attacks on File Backup Services using
Content-Defined Chunking* by Boris Alexeev, Colin Percival, and Yan X Zhang (`arXiv:2504.02095`).

Every definition and theorem lives in `namespace Papers.arxiv_2504_02095`, exported via
`Papers/arxiv_2504_02095.lean`, and builds directly on canonical `Mathlib` algebra/finite-field
carriers (`ZMod`, `Polynomial`, `AdjoinRoot`, `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`)
and `CslibFrontier` information-theory and Markov-chain APIs (`Cslib.Probability.PMF.entropy`,
`conditionalEntropy`, `mutualInfo`, `conditionalSnd`, `Cslib.Probability.MarkovChain.hittingTime`).

## Module Structure

| Module | Source Coverage | Summary |
| --- | --- | --- |
| `Papers/arxiv_2504_02095.lean` | Umbrella | Re-exports all five modules below |
| `Papers/arxiv_2504_02095/Defs.lean` | §1–§2, App. A.3–A.4 | General CDC scanner, rolling hash spec, encryption-invariant wire lengths, compression ambiguity, deduplication oracle |
| `Papers/arxiv_2504_02095/Tarsnap.lean` | §3.1 (Attacks 1–2, Eq. 3.1) | Tarsnap running polynomial hash over `ZMod p`, normalization, ratio formula, candidate-set overlap recovery |
| `Papers/arxiv_2504_02095/Borg.lean` | §3.2 (Attacks 3–4) | 32-bit Buzhash over `GF(2)[X]/⟨X³² - 1⟩`, 11-dim shift kernel, linear-system & two-clash unit inversion recovery |
| `Papers/arxiv_2504_02095/Restic.lean` | §3.3 (Attacks 5–6) | 64-byte Rabin fingerprint over `GF(2)[X]`, linear elimination, GCD with `X^{2^{53}} + X`, prime-degree irreducible counts & error bounds |
| `Papers/arxiv_2504_02095/PostParametrization.lean` | §4.1–§4.2 (Ex. 1–4, Table 1, Attack 7) | Shannon entropy & mutual information leakage, bounded geometric chunks, DNA 1-SNP & 5-SNP table, Attack 7 soundness & Markov chain hitting time |

## Paper-to-Lean Declaration Map

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2504_02095.*`) |
| --- | --- |
| CDC scheme & breakpoints (`main.tex:47-61`) | `ChunkingScheme`, `cdcChunk`, `cdcChunkingScheme`, `IsBreakpoint`, `RollingHashSpec` |
| Encryption-invariant chunk lengths (`main.tex:92-98`) | `observedLengths`, `observedLengths_after_encrypt`, `observedLengths_comp_encrypt` |
| Compression ambiguity (`main.tex:125`) | `compressionCandidates`, `mem_compressionCandidates_and_card_le` |
| Random chunking clash probability (`main.tex:129-134`) | `randomClashProb`, `randomClashProb_prefix_zeros` |
| Appendix A.4 Deduplication Oracle (`main.tex:654-658`) | `EndsAtSplit`, `IsAtomicChunk`, `dedupOracle_sound`, `dedupOracle_not_emitted_of_not_endsAtSplit` |
| Tarsnap parameters & window bound (`main.tex:166-191`) | `tarsnapMeanChunkSize`, `tarsnapMaxChunkSize`, `tarsnapWindowBound`, `tarsnapWindowBound_maxChunkSize` |
| Tarsnap hash, scaling & normalization (`main.tex:179-203`) | `tarsnapRunningHash`, `tarsnapPolySum`, `isTarsnapClash_smul_iff`, `hasTarsnapClashAt_normalize_iff` |
| Equation (3.1) `eqn:x1` (`main.tex:218`) | `tarsnap_ratio_eq`, `tarsnap_ratio_unique` |
| Attack 1: Tarsnap Known Plaintext (`main.tex:206-226`) | `tarsnap_attack1_sound` |
| Attack 2: Tarsnap Chosen Plaintext (`main.tex:233-260`) | `tarsnapAttack2Candidates`, `tarsnap_attack2_overlap_mem`, `tarsnap_attack2_full_recovery` |
| Borg 32-bit Buzhash & shift invariance (`main.tex:268-287`) | `BitWord`, `cyclicShift`, `buzhashWindow`, `IsBorgClash`, `buzhash_shift_invariant`, `borgShiftSubspace` |
| Attack 3: Borg Known Plaintext (`main.tex:272-292`) | `borgLinearSystem`, `borgShiftSubspace_le_ker`, `borg_attack3_recovery_of_finrank_eq`, `borg_attack3_equation_counts` |
| Borg `GF(2)[X]/⟨X³² - 1⟩` algebra (`main.tex:294-319`) | `BorgRing`, `bitWordEquivBorgRing`, `sum_borgX_4096_eq_zero`, `sum_borgX_4095_eq`, `borg_isUnit_iff_eval1` |
| Attack 4: Borg Chosen Plaintext (`main.tex:294-332`) | `borg_binary_clash_eq`, `borg_two_clash_elim`, `borg_attack4_recovery` |
| Restic 64-byte Rabin fingerprint (`main.tex:337-362`) | `bytesToBits`, `bitsToPoly`, `IsResticClash`, `isResticClash_iff_X_pow_dvd`, `isResticClash_linear_comb` |
| Attack 5: Restic Known Plaintext (`main.tex:364-376`) | `restic_attack5_exists_low_degree`, `restic_attack5_recover_low_bits`, `restic_irred_parity`, `restic_attack5_remaining_candidates_card` |
| Attack 6: Restic Chosen Plaintext (`main.tex:383-398`) | `resticCandidateRemainders`, `ncard_resticCandidateRemainders`, `restic_attack6_gcd_dvd` |
| Restic irreducible counts & error bounds (`main.tex:398`) | `ncard_irredPolysZMod2_prime`, `ncard_irredPolysZMod2_53`, `expected_irred_divisors_eq`, `prob_two_irred_divisors_lt`, `restic_false_positive_prob` |
| Example `ex:unchunked` (`main.tex:470-473`) | `known_file_detection_under_encryption` |
| Information-theoretic leakage (`main.tex:475,542`) | `mutualInfo_deterministic_obs`, `conditionalEntropy_deterministic_obs`, `conditionalEntropy_eq_zero_of_injOn`, `conditionalSnd_eq_pure_of_unique_preimage` |
| Bounded geometric chunks, rates, Ex. `ex:music` (`main.tex:480-502`) | `truncatedGeomPMF`, `truncatedGeom_expected_excess`, `leakage_rate_and_music_identities` |
| Example `ex:DNA` & Table 1 (`main.tex:506-556`) | `DNABase`, `dna_single_snp_total_entropy`, `dna_single_snp_leaked_bits`, `dna_single_snp_AC_unique`, `dnaTablePMF`, `dnaTablePMF_entropy_bounds`, `dna_five_snp_table_realization` |
| Attack 7: Partially Chosen Chunked (`main.tex:572-600`) | `Attack7Trace`, `attack7_first_chunk_lengths_injective`, `eliminationChain`, `hittingTime_eliminationChain`, `attack7_expected_suffix_length`, `attack7_speedup_factor` |
| Example Citizenship (`main.tex:602-606`) | `citizenship_borg_restic_expected_bytes`, `citizenship_tarsnap_expected_bytes` |
| Joint non-vacuity witnesses | `cdc_framework_nonvacuity`, `tarsnap_attack2_nonvacuity`, `borg_algebra_nonvacuity`, `restic_attacks_nonvacuity`, `post_parametrization_nonvacuity` |

## Formalization Notes

Three local algebraic/counting statements in `arXiv:2504.02095` require minor precision refinements
to hold verbatim as stated, each witnessed by a theorem under standard Lean axioms together with
the exact repaired statement used in the downstream attack proofs:

1. **Borg polynomial sum (`main.tex:304`, `arXiv:2504.02095`)**: The text writes
   `∑_{i=0}^{4095} X^i = 0 ∈ GF(2)[X]`, which does not hold in the unquotiented polynomial ring
   `GF(2)[X]` (witness: `Papers.arxiv_2504_02095.sum_X_4096_ne_zero_poly`, since the coefficient
   of `X⁴⁰⁹⁵` is `1`). Working in the quotient ring `BorgRing = GF(2)[X] / ⟨X³² - 1⟩` where `X³² = 1`
   gives the intended identity `Papers.arxiv_2504_02095.sum_borgX_4096_eq_zero`, from which
   `∑_{i=0}^{4094} X^i = X³¹` (`Papers.arxiv_2504_02095.sum_borgX_4095_eq`) follows.
2. **Borg target-subspace dimension and universal 11-dimensional shift kernel (`main.tex:281,287,308,320,447`, `arXiv:2504.02095`)**:
   A 32-bit word constrained to have 21 trailing zero bits leaves `32 - 21 = 11` unconstrained top
   bits, so the target subspace `borgTargetSubspace` has `GF(2)`-dimension `11` (`2¹¹ = 2048`
   choices rather than `2¹⁰`; witness: `Papers.arxiv_2504_02095.finrank_borgTargetSubspace`).
   Correspondingly, adding any constant word `c` whose cyclic shift `s³¹(c)` lies in
   `borgTargetSubspace` to every table entry preserves all Borg clashes
   (`Papers.arxiv_2504_02095.buzhash_shift_invariant`), producing a universal 11-dimensional
   kernel subspace `borgShiftSubspace ≤ LinearMap.ker (borgLinearSystem w)`
   (`Papers.arxiv_2504_02095.finrank_borgShiftSubspace`,
   `Papers.arxiv_2504_02095.borgShiftSubspace_le_ker`). This clarifies both Attack 3 (where `390`
   clashes give `8190 < 2¹³ = 8192` equations yet suffice modulo the 11-dimensional shift kernel;
   `Papers.arxiv_2504_02095.borg_attack3_recovery_of_finrank_eq`) and Attack 4 (where recovery
   recovers the table uniquely modulo `borgShiftSubspace`;
   `Papers.arxiv_2504_02095.borg_attack4_recovery`).
3. **Prime-degree hypothesis in the irreducible polynomial count (`main.tex:398`, `arXiv:2504.02095`)**:
   The text states that there are `(2^d - 2) / d` irreducible polynomials of degree `d` over
   `GF(2)`. For composite `d` such as `d = 4`, `4 ∤ 2⁴ - 2 = 14` (witness:
   `Papers.arxiv_2504_02095.not_dvd_irred_formula_four`). The formula holds whenever `d` is prime
   (`Papers.arxiv_2504_02095.ncard_irredPolysZMod2_prime`), including Restic's prime degree
   `d = 53` (`Papers.arxiv_2504_02095.ncard_irredPolysZMod2_53`, giving `169947155749830`
   irreducible polynomials), so all downstream Restic Attack 6 probability bounds hold verbatim.
