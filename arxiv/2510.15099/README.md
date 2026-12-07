# Adaptive Base Representation Theorem: An Alternative to Binary Number System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ravin Kumar**, *"Adaptive Base Representation Theorem: An Alternative to Binary Number System"*, `arXiv:2510.15099v1`.

## Source & Attribution

- **Title**: *Adaptive Base Representation Theorem: An Alternative to Binary Number System*
- **Author(s)**: Ravin Kumar
- **Copyright**: Copyright © 2025 Ravin Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15099 (`arXiv:2510.15099v1`); DOI: https://doi.org/10.1007/978-981-96-7499-2_37; Smart Trends in Computing and Communications. SmartCom 2025. Lecture Notes in Networks and Systems, vol 1458. Springer, Singapore
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate recurrences, closed-form base analyses, examples, and main theorems of `arXiv:2510.15099v1` are formalized inside `namespace Papers.arxiv_2510_15099` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture hypotheses.

### Canonical Carriers

- **$n$-bit sequences**: `Fin n → Fin 2` (with index `0` as the least significant bit $d_0$), bridged canonically to `Mathlib`'s radix-2 equivalence `finFunctionFinEquiv : (Fin n → Fin 2) ≃ Fin (2 ^ n)`, `BitVec n` (`BitVec.equivFin`), and $\mathbb{F}_2$-vector spaces `Fin n → ZMod 2`.
- **Representable integer ranges**: `Set ℤ` (`Set.Ico (0 : ℤ) (2 ^ n)`).
- **Bit usage & Hamming `(7, 4)` coding**: `Mathlib`'s `hammingNorm` and `TauCeti.binaryHammingCode 3` (`TauCeti.hammingParityCheck 3`, `TauCeti.NonzeroBitVec 3`) from `PaperLib.InformationTheory.Coding.BinaryHamming`.

## Module Map

| Module | Contents | Source Sections (`arXiv:2510.15099v1`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_15099/Defs.lean` | `bnsBaseRec`, `abrBase`, `abrSign`, `bnsValue`, `abrValue`, `bnsSet`, `abrSet`, `bnsBitVecEquiv`, `bnsEquivFin`, and `bnsSet_eq_Ico` ($\mathbb{B}_n = [0, 2^n) \cap \mathbb{Z}$). | Sections 3.1, 3.2, and 4 |
| `Papers/arxiv_2510_15099/Bases.lean` | Closed-form base identities (`bnsBaseRec_eq_two_pow`, `sum_bnsBaseRec`, `bnsValue_le_sum_bnsBaseRec`, `sum_odd_abrBase`, `abrBase_odd`, `abrBase_even_of_pos`, `abrBase_even_eq_two_pow`, `abrBase_even_eq_bnsBaseRec`), positivity and strict monotonicity (`abrBase_pos`, `abrBase_strictMono`), Table 1 (`abrBase_table1`, $n = 16$), parity/2-bit block decompositions (`abrValue_two_mul_add_one`, `abrValue_two_mul_add_two`), and maximum-value ABR codeword (`abrMaxCodeword`, `abrSign_abrMaxCodeword`, `abrValue_abrMaxCodeword`, `abrValue_abrMaxCodeword_even_eq_sum_odd`). | Sections 4 and 5.1 (Table 1) |
| `Papers/arxiv_2510_15099/Theorem.lean` | Base cases $n = 1$ (`abrSet_one_eq_bnsSet_one`) and $n = 2$ (`abrSet_two_eq_bnsSet_two`), explicit $\mathbb{F}_2$-linear bit-level bijection `abrToBns` (`abrToBnsLinear`) satisfying `abrValue_eq_bnsValue_abrToBns`, inductive extension steps (`abrSet_two_mul_add_one_of_eq`, `abrSet_two_mul_add_two_of_eq`), the **Adaptive Base Representation Theorem** (`abr_theorem` for $n \ge 1$ and `abrSet_eq_bnsSet` for all $n \in \mathbb{N}$), uniqueness (`abrValue_injective`, `abrValue_injective_of_abrSet_eq_bnsSet`, `existsUnique_abr_of_mem_bnsSet`, `existsUnique_abr_of_bounds`), `abrMaxCodeword_eq_symm_all_ones`, and canonical bijections `abrEquivFin` and `abrEquivBitVec`. | Section 4 (Theorem & Proof) |
| `Papers/arxiv_2510_15099/Analysis.lean` | Verification of Table 2 (`abr_table2`, $n = 4$), Hamming-weight bit usage (`bitUsage`, `bitUsage_eq_hammingNorm`), closed-form all-ones ABR values and interior bounds (`abrValue_all_ones_even`, `abrValue_all_ones_odd`, `abrValue_all_ones_gt_half`, `abrValue_all_ones_lt_two_pow_sub_one`, `abrValue_all_ones_four`), maximum-codeword bit usage (`bitUsage_abrMaxCodeword`), and 16-row Figure 1 percentage verification (`bitUsage_fig1_percentages`); the 1-byte BNS/ABR steganographic bijection (`steganographyRightNibble`, `steganography_fig2_example`, `steganography_fig2_distinct_bns`; Figure 2); and systematic Hamming `(7, 4)` single-bit error correction for ABR codewords (`hamming74Encode`, `hamming74Correct`, `hamming74_syndrome_coords`, `hamming74_syndrome_error_pos`, `hamming74Correct_abrValue_single_error`, `hamming74Correct_abr_single_error`, `hamming74_table3_table4_thirteen`, `hamming74_table3_table4_full_codewords`; Tables 3–4). | Sections 5.2 and 6.1 (Tables 2–4, Figures 1–2) |
| `Papers/arxiv_2510_15099.lean` | Top-level umbrella re-exporting all modules of the formalization. | Full paper |
