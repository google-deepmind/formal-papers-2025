# Successive Randomized Compression (`arXiv:2504.06475v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Successive randomized compression: A randomized algorithm for the compressed MPO-MPS product*
- **Author(s)**: Chris Camaño, Ethan N. Epperly, Joel A. Tropp
- **Copyright**: Copyright © 2026 Chris Camaño, Ethan N. Epperly, Joel A. Tropp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06475 (`arXiv:2504.06475v2`); DOI: https://doi.org/10.22331/q-2026-03-10-2022; *Quantum* 10, 2022 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, algorithms, theorems, propositions, and proofs of Chris Camaño, Ethan N. Epperly, and Joel A. Tropp, *Successive randomized compression: A randomized algorithm for the compressed MPO-MPS product* (`arXiv:2504.06475v2`, `report.tex` lines 1–1365). Every declaration resides in `namespace Papers.arxiv_2504_06475`, compiles with zero `sorry`s, and depends strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external literature megatheorems or conjecture axioms.

The formalization builds directly on canonical shared mathematical carriers from `Mathlib`, `TauCeti`, and `PaperLib`, including `Matrix.colProj`, `Matrix.matrixFrobNorm`, `Matrix.bestRankApprox` (`PaperLib.Analysis.Matrix.LowRankTangent`), `Matrix.khatriRao` / `Matrix.piKhatriRao` (`PaperLib.LinearAlgebra.Matrix.CrossApproximation`), `TensorTrain.TTDecomposition` / `TensorTrain.AdmitsTTWithRanks` (`PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain`), `TensorTrain.TTOperator` (`PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Operator`), `Matrix.exists_unitary_mul_isUpperTriangularRect` (`PaperLib.Analysis.Matrix.MatrixQR`), Gaussian/Wishart laws (`PaperLib.Probability.RandomMatrix.{GaussianComparison,ComplexGaussianMatrix,ComplexWishartInverse}` and `TauCeti.Probability.Distributions.Wishart.Inverse.Moments`), and polynomial zero-locus nullity (`TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2504_06475/Defs.lean) | Randomized QB (`randomizedQB`), `MPS` (`TensorTrain.TTDecomposition`) & `MPO` (`TensorTrain.TTOperator`), `mpoApplyMPS`, `IsRightCanonical`, `AdmitsMPSWithBondDim`, `suffixPrefixUnfolding`, Gaussian/Khatri–Rao laws, `IsIsotropicColLaw`, `looErrorEstSq`, `normEstSq` |
| [GaussianQB.lean](Papers/arxiv_2504_06475/GaussianQB.lean) | Theorem 1 (`thm:gaussian`): real (`α = 1`, for real `A`) & complex (`α = 0`, for complex `A`) Gaussian QB expected squared Frobenius error bounds, plus exact recovery over both `ℝ` and `ℂ` (`gaussianQB_exact_complex_of_realGaussian`) and `Fin 3 × Fin 4` witness |
| [KhatriRaoQB.lean](Papers/arxiv_2504_06475/KhatriRaoQB.lean) | Theorem 2 (`thm:khatri-rao`, Appendix A): Khatri–Rao exact recovery a.s. (real & complex), full-column-rank a.s., isotropy & fourth-moment `MemLp` bounds + `n = 2` witness |
| [ErrorEstimation.lean](Papers/arxiv_2504_06475/ErrorEstimation.lean) | Appendix C (`sec:approx`): deterministic LOO identity, Theorem 4 (`thm:loo`), Proposition 5 (norm estimation unbiasedness & `O(1/p)` variance decay), Section C.3 (`app:qr-updating`) block QR & `G'` update + `Fin 2 × Fin 2` witnesses |
| [SRC.lean](Papers/arxiv_2504_06475/SRC.lean) | Section 3 & Algorithm 1 (`alg:rand-MPO--MPS`): thin QR (`thinQ`, `thinR`), `srcCompress`, unconditional right-canonical form (`isRightCanonical_srcCompress`), and MPO prefix/suffix coordinate invariance (`mpoPrefixMat_eq_of_eq_lt`, `mpoSuffixMat_eq_of_eq_ge`) |
| [TailIsometries.lean](Papers/arxiv_2504_06475/TailIsometries.lean) | Index-splitting equivalences (`headTailEquiv`, `appendLastEquiv`), `mpsTailMat`, and `tailStepIsometry` identities for right-canonical MPS tails |
| [SRCContraction.lean](Papers/arxiv_2504_06475/SRCContraction.lean) | Tensor-network contraction identities connecting `srcPrefixSketch`, `srcSuffixEnv`, `srcUnfoldingSketch`, `suffixPrefixUnfolding_mpoApplyMPS_eq`, and `(srcCompress χBar H ψ Ω).eval` to iterated tail projectors on `H |ψ⟩` |
| [SRCExact.lean](Papers/arxiv_2504_06475/SRCExact.lean) | Theorem 3 (`thm:src-exact`, Appendix B): orthonormal unfolding bases (`unfoldingColBasis`, `unfoldingBaseMat`), deterministic exactness (`srcCompress_eval_eq_of_baseExact`), and marginalization (`srcCompress_exact_real`, `srcCompress_exact_complex`) |
| [SRCLinearCombo.lean](Papers/arxiv_2504_06475/SRCLinearCombo.lean) | Section 3.6 extension (`mpoMpsLinearCombo`, `srcLinearCombo`), unconditional right-canonical form, contraction & almost-sure exactness theorems, and concrete `n = 3, d = 2, χBar = 2, t = 2` rank-2 witness |

## Source Mapping

| Source Item (`report.tex`) | Lean Declaration(s) in `Papers.arxiv_2504_06475` |
|:--- |:--- |
| Randomized QB & properties (`sec:randomized-qb`, lines 238–249) | `randomizedQB`, `randomizedQB_eq_mul_conjTranspose_mul`, `randomizedQB_eq_of_qr`, `randomizedQB_eq_self_iff_range_le`, `randomizedQB_eq_self_iff_rank_eq`, `randomizedQB_mul_left_isometry`, `matrixFrobNorm_sub_randomizedQB_sq_le`, `matrixFrobNorm_sub_colProj_sq_mono` |
| Theorem 1 (`thm:gaussian`, `eq:randomized_qb_error`, lines 253–269) | `gaussianQB_exact_complex`, `gaussianQB_exact_real`, `gaussianQB_exact_complex_of_realGaussian`, `gaussianQB_expected_error_complex`, `gaussianQB_expected_error_real`, `exists_gaussianQB_witness_fin_three_four` |
| Khatri–Rao product & laws (`sec:krp`, lines 298–315) | `Matrix.khatriRao`, `Matrix.piKhatriRao`, `khatriRaoRealGaussianLaw`, `khatriRaoComplexGaussianLaw`, `isIsotropicColLaw_khatriRaoRealGaussianCol`, `isIsotropicColLaw_khatriRaoComplexGaussianCol` |
| Theorem 2 (`thm:khatri-rao`, lines 326–334; Appendix A, lines 1102–1124) | `ae_rank_mul_piKhatriRao_eq_real`, `ae_rank_mul_piKhatriRao_eq_complex`, `khatriRaoQB_exact_real`, `khatriRaoQB_exact_complex`, `khatriRaoQB_exact_real_uniform`, `khatriRaoQB_exact_complex_uniform`, `exists_fin_two_khatriRaoQB_witness` |
| Section 3 & Algorithm 1 (`sec:alg`, `alg:rand-MPO--MPS`, lines 351–672) | `thinQ`, `thinR`, `srcRank`, `srcPrefixSketch`, `srcSuffixEnv`, `srcUnfoldingSketch`, `srcRFactor`, `srcCompress`, `isRightCanonical_srcCompress`, `srcCompress_eval_eq_tailProj` |
| Theorem 3 (`thm:src-exact`, lines 678–680; Appendix B, lines 1125–1144) | `unfoldingColBasis`, `unfoldingBaseMat`, `tailProj_eq_of_srcScheme`, `srcCompress_eval_eq_of_baseExact`, `srcCompress_exact_real`, `srcCompress_exact_complex` |
| Linear combinations (`sec:alg` §3.6, lines 706–718) | `mpoMpsLinearCombo`, `srcLinearCombo`, `isRightCanonical_srcLinearCombo`, `srcLinearCombo_eval_eq_tailProj`, `srcLinearCombo_exact_real`, `srcLinearCombo_exact_complex`, `exists_fin_three_src_and_linearCombo_witness` |
| Leave-one-out identity & Theorem 4 (`thm:loo`, lines 1170–1225) | `looErrorEstSq`, `loo_inv_colNormSq_eq`, `looErrorEstSq_eq_of_qr`, `loo_error_est_unbiased_of_indep`, `loo_error_est_unbiased_and_ge`, `loo_error_est_unbiased_and_ge_of_rank_eq`, `exists_fin_two_gaussian_loo_witness` |
| Norm estimation (`eq:norm_est`, Proposition Norm estimation, lines 1243–1264) | `normEstSq`, `normEst`, `normEst_eq_of_qr`, `normEstSq_eq_of_qr`, `normEstSq_unbiased`, `variance_normEstSq_eq_div`, `exists_isotropic_rademacher_normEst_witness` |
| Block QR & `G'` updating (`app:qr-updating`, lines 1288–1329) | `block_qr_update_orthonormal_and_eq`, `isUpperTriangular_reindex_fromBlocks`, `block_upper_inv_conjTranspose`, `looErrorEstSq_block_upper_eq`, `exists_fin_two_loo_and_qr_update_witness` |

## Formalization Notes

- **Theorem 1 real-Gaussian (`α = 1`) expected error specialization (`GaussianQB.lean`, `report.tex:232, 253-269`)**: Section 2.1 sets ambient `A ∈ ℂ^{M × N}` and Theorem 1 (`thm:gaussian`, citing Halko–Martinsson–Tropp Theorem 10.5 and Tropp–Yurtsever–Udell–Cevher Fact A.2) states the `α = 0` (complex normal) and `α = 1` (real normal) expected Frobenius error bounds for `A`. Both cited references establish the sharp `α = 1` bound `(1 + r / (p - r - 1)) ‖A - A_r‖_F²` for real matrices `A ∈ ℝ^{M × N}` with real standard normal `Ω`, and the `α = 0` bound `(1 + r / (p - r)) ‖A - A_r‖_F²` for complex matrices `A ∈ ℂ^{M × N}` with complex standard normal `Ω`. In `GaussianQB.lean`:
  - Exact recovery when `A.rank ≤ p` is formalized over both `ℝ` and `ℂ` for real and complex Gaussian `Ω` (`gaussianQB_exact_real`, `gaussianQB_exact_complex`, and `gaussianQB_exact_complex_of_realGaussian`).
  - The sharp expected squared Frobenius error bounds are formalized for complex `A` with complex Gaussian `Ω` (`gaussianQB_expected_error_complex`, `r + 1 ≤ p`, `α = 0`) and for real `A` with real Gaussian `Ω` (`gaussianQB_expected_error_real`, `r + 2 ≤ p`, `α = 1`, matching `[HMT11, Thm 10.5]` and `[TYUC17a, Fact A.2]`).
  - The cited proof of `[HMT11, Thm 10.5]` does not directly carry over to mixed complex `A ∈ ℂ^{M × N}` with real Gaussian `Ω` (`realGaussianComplexMatrix N p`), because `V₁ᴴ Ω` and `V₂ᴴ Ω` are correlated and the intermediate HMT Theorem 9.1 bound `‖A - A_r‖_F² + ‖A V₂ Ω₂ Ω₁†‖_F²` can exceed `(1 + r / (p - r - 1)) ‖A - A_r‖_F²` in expectation (e.g., for `V₁ = [I_r; i I_r]/√2` and `V₂` containing `conj(V₁)` when `r = 1, p ≥ 6`), while realification `A ↦ [Re A; Im A] ∈ ℝ^{2M × N}` doubles the rank parameter `r` to `2r`.
- **Parameter & totalization guards**:
  - Section 3.6 (`SRCLinearCombo.lean`, `report.tex:706-718`): `srcLinearCombo_exact_real` and `srcLinearCombo_exact_complex` require `hn : 0 < n` (at `n = 0` an empty MPS evaluates to `1`, whereas `mpoMpsLinearCombo α H ψ` evaluates to `∑ i, α i`).
  - Theorem 4 (`ErrorEstimation.lean`, `thm:loo`, `report.tex:1209-1219`): `loo_error_est_unbiased_and_ge` and `loo_error_est_unbiased_and_ge_of_rank_eq` index the sketch column count as `p + 1` so the `p - 1` comparison rank is `p ≥ 0` without natural-number subtraction truncation.
  - Proposition 5 (`ErrorEstimation.lean`, `report.tex:1255-1264`): `normEstSq_unbiased` and `variance_normEstSq_eq_div` assume `hp : 1 ≤ p` to guard division by `p`.

## Non-Theorem Prose & Typographical Notes

- Sections `sec:previouswork` (lines 728–871), `sec:comp` (lines 872–979), `sec:time-evolution` (lines 980–1092), `sec:adaptivity` (lines 1265–1287), and the asymptotic operation-count tables (`eq:runtimes`, `tab:Complete_operation_counts`) describe literature background, empirical synthetic/TDVP spin-chain benchmarks, an adaptive stopping-loop heuristic around the formalized Theorem 4 and Proposition 5 estimators, and informal cost counts; they carry no formal theorem claims beyond the mathematical results listed above.
- Minor typographical slips noted in `report.tex` (with no impact on the mathematical results):
  - `report.tex:532` refers to "left canonical form" where right canonical form is meant (cf. `report.tex:355,617`).
  - `report.tex:658` (`alg:rand-MPO--MPS` line 8) prints `\psi^{(n)}(c,e)` where the left MPS bond index is `a` (as on line 15, `report.tex:665`), and `report.tex:669` repeats the dummy summation index `d`.
  - `report.tex:711` prints `\alpha` without subscript `i` (cf. `report.tex:714,716`).
  - `report.tex:1299` (`app:qr-updating`) prints `Z := Y - Q R'` instead of `Z := Y' - Q R'`.
