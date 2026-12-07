# Verification Challenges in Sparse Matrix Vector Multiplication in High Performance Computing: Part I

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: Junchao Zhang (Argonne National Laboratory)
- **Title**: *Verification Challenges in Sparse Matrix Vector Multiplication in High Performance Computing: Part I*
- **e-Print**: `arXiv:2510.13427v1` (EPTCS 432, 2025, pp. 98–105, DOI: `10.4204/EPTCS.432.11`)
- **Namespace**: `Papers.arxiv_2510_13427`

## Source & Attribution

- **Title**: *Verification Challenges in Sparse Matrix Vector Multiplication in High Performance Computing: Part I*
- **Author(s)**: Junchao Zhang
- **Copyright**: Copyright © 2025 Junchao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13427 (`arXiv:2510.13427v1`); DOI: https://doi.org/10.4204/EPTCS.432.11; EPTCS 432, 2025, pp. 98-105
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, data structures, verification obligations, and concrete benchmark datasets in Sections 1–4 and Appendices A–B of `arXiv:2510.13427v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Matrix` and `Matrix.CSR` carriers (`PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow`). Following Section 3 of the paper ("without counting floating point round-off errors"), arithmetic operations are formalized over arbitrary semirings and rings (as well as concrete integer and rational instantiations for the `32 × 36` benchmark and the `1e-6` verification threshold in both `seq.c` and `mpibasic.c`).

Note on omitted figure files: the staged arXiv source directory contains `main.tex` without the external PDF graphics `figs/SEQCSR.pdf` (Figure 1) and `figs/MPICSR.pdf` (Figure 3). Accordingly, `sample4x12SeqMat` in `SequentialSpMV.lean` is an illustrative `4 × 12` non-vacuity witness matching Figure 1's caption dimensions (not a transcription of the omitted graphic), and `three_rank_benchmark_*` in `BenchmarkVerification.lean` instantiate the concrete `32 × 36` `mpibasic.c` dataset across 3 ranks (illustrating Figure 3's 3-rank partitioning).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Section 3 (Figure 2), & Section 4 (Figure 3): PETSc `MATSEQAIJ`, `VECSEQ`, `MpiLayout`, `MATMPIAIJ`, and `VECMPI` carriers | `Papers/arxiv_2510_13427/Defs.lean` | `SeqVec`, `SeqVec.equivFun`, `IsColConformable`, `IsRowConformable`, `SeqMat`, `SeqMat.activeNnz`, `SeqMat.rowNnz`, `SeqMat.toCSR`, `SeqMat.equivCSROfExact`, `SeqMat.toMatrix`, `petscBlockSize`, `sum_petscBlockSize_eq`, `MpiLayout`, `petscDefaultLayout`, `MpiLayout.IsEven`, `MpiLayout.exscanOffset`, `MpiVec`, `MpiMat` |
| Section 2, Section 3 (Figure 2), & Appendix A (`seq.c`): sequential SpMV kernel, dense verification, squared 2-norm harness, and `4 × 12` non-vacuity witness | `Papers/arxiv_2510_13427/SequentialSpMV.lean` | `seqSpMVRow`, `seqSpMVRowLoop`, `seqSpMVRowLoop_eq_seqSpMVRow`, `seqSpMV`, `seqSpMVConformable`, `seqSpMV_eq_toMatrix_mulVec`, `seqSpMV_apply_eq_sum`, `seqSpMVRowLoop_eq_sum`, `squaredErrorNorm`, `squaredErrorNorm_seqSpMV_eq_zero`, `squaredErrorNorm_eq_zero_iff`, `seqVerifyExitCode`, `seqVerifyExitCode_seqSpMV_eq_zero`, `sample4x12SeqMat`, `slack4x12SeqMat`, `exists_sample4x12_seq_csr_witness` |
| Section 4 & Appendix B (`mpibasic.c`): PETSc block layouts, Verification Condition 1, evenness sharpness, `MPI_Exscan`, `disp[]` recurrence, and vector slicing | `Papers/arxiv_2510_13427/MpiLayout.lean` | `petscBlockSize_const_iff_mod_eq_zero`, `MpiLayout.isEven_petscDefaultLayout_iff`, `exists_not_isEven_of_mod_eq_zero`, `MpiLayout.exscanOffset_zero`, `MpiLayout.exscanOffset_succ`, `MpiLayout.exscanOffset_petscDefaultLayout`, `mpiDispRec`, `mpiDispRec_eq_exscanOffset`, `MpiLayout.disjoint_rankInterval`, `MpiLayout.biUnion_rankInterval`, `MpiLayout.sigmaEquivFin`, `distributeVec` |
| Section 4 & Appendix B (`mpibasic.c`): shifted local CSR submatrix, `MPI_Allgather`/`MPI_Allgatherv` dispatch, `MpiMat`-wired sub-SpMV (Verification Condition 2), `MPI_Allreduce`, and exit code | `Papers/arxiv_2510_13427/MpiSpMV.lean` | `mpiLocalRowPtrRec`, `mpiLocalRowPtr`, `mpiLocalRowPtr_eq_rec`, `mpiLocalNnz`, `sum_mpiLocalNnz_eq`, `mpiLocalCSR`, `mpiLocalCSR_toMatrix_apply`, `distributeMat`, `mpiAllgatherv`, `mpiAllgatherEvenOfIsEven`, `mpiAllgatherEven`, `mpiAllgatherDispatch`, `mpiMatSpMV`, `mpiLocalSpMV`, `mpiLocalSpMV_a_eq_seqSpMVRowLoop`, `mpiLocalSpMV_eq_toMatrix_mulVec`, `mpiLocalSpMV_eq_global_mulVec`, `mpiAllgatherv_mpiLocalSpMV`, `mpiLocalSpMVDispatch`, `mpiLocalNormSq`, `mpiAllreduceNormSq`, `mpiAllreduceNormSq_mpiLocalSpMV_eq_zero`, `mpiVerifyExitCode`, `mpiVerifyExitCode_mpiLocalSpMV_eq_zero` |
| Appendix A (`seq.c`) & Appendix B (`mpibasic.c`): hardcoded `32 × 36` CSR benchmark dataset and structural verification | `Papers/arxiv_2510_13427/BenchmarkData.lean` | `benchmarkGi`, `benchmarkGj`, `benchmarkGa`, `benchmarkXa`, `benchmarkZa`, `benchmarkSeqMat`, `benchmarkSeqMatRing`, `benchmarkCSR`, `benchmarkCSRRing`, `benchmarkCSR_isStrict`, `benchmarkCSR_isRowSorted`, `benchmarkStrictCSR`, `benchmarkCSR_rectBandwidth`, `benchmarkSeqMatWithSlack`, `benchmarkSeqMatWithSlack_toCSR` |
| Appendix A (`seq.c`) & Appendix B (`mpibasic.c`): end-to-end sequential, arbitrary-`size` MPI (incl. `1e-6` over `ℚ`), 3-rank even, and 5-rank uneven benchmark verifications | `Papers/arxiv_2510_13427/BenchmarkVerification.lean` | `seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ`, `benchmarkSeqMatRing_toMatrix_mulVec_eq_benchmarkZaRing`, `seqVerifyExitCode_benchmark_one_e_minus_six`, `rowLayout`, `colLayout`, `sum_rowLayout_localSize`, `sum_colLayout_localSize`, `mpiAllgatherDispatch_benchmarkXa`, `mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa`, `mpiAllreduceNormSq_benchmarkCSR_eq_zero`, `mpiVerifyExitCode_benchmark_one_e_minus_six`, `three_rank_benchmark_row_layout`, `three_rank_benchmark_col_layout`, `three_rank_benchmark_rank0_verification`, `three_rank_benchmark_rank1_verification`, `three_rank_benchmark_rank2_verification`, `five_rank_uneven_mpi_verification` |
