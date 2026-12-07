# Operator $\ell^\infty \to \ell^\infty$ norm of products of random matrices with iid entries

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-Christophe Mourrat's paper *Operator $\ell^\infty \to \ell^\infty$ norm of products of random matrices with iid entries* (`arXiv:2502.06711`, `matrix_norms.tex`).

## Source & Attribution

- **Title**: *Operator $\ell^\infty \to \ell^\infty$ norm of products of random matrices*
- **Author(s)**: Jean-Christophe Mourrat
- **Copyright**: Copyright © 2025 Jean-Christophe Mourrat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06711v2 (`arXiv:2502.06711v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, remarks, and optimality counterexamples in `matrix_norms.tex` (`arXiv:2502.06711`) are formalized in Lean 4 under `namespace Papers.arxiv_2502_06711` using Mathlib's `Matrix.Norms.Operator` norm on `Matrix (Fin m) (Fin n) ℝ`, `TauCeti.wassersteinEDist`, `TauCeti.Probability.paretoMeasure`, and `gaussianReal`.

Every declaration in `Papers/arxiv-2502.06711.lean` and `Papers/arxiv-2502.06711/*.lean` compiles cleanly with zero `sorry`s and relies strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Joint non-vacuity of the main hypotheses is verified on explicit standard Gaussian infinite-product spaces (`exists_gaussian_randomMatrixProd_witness`, `exists_gaussian_leftOnes_randomMatrixProd_witness`, `exists_gaussian_rightOnes_randomMatrixProd_witness`).

## Module Map

| Module | Paper Sections / Labels | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2502.06711.lean` | Umbrella export | Imports all 16 submodules |
| `Defs.lean` | Eq. `e.def.norm`, Eq. `e.elentary.11`, Remark 1.7 (`r.triv`), Lemma 1.11 (`l.decomp`, `e.decomp1`) | `linfty_opNorm_eq_sup'_sum_abs`, `ones`, `ones_mul_ones`, `linfty_opNorm_mul_ones_mul`, `rectProd`, `randomMatrixProd`, `TendstoInProbBalanced` |
| `GaussianApprox.lean` | Proposition 3.1 (`p.gaussian`, `e.gaussian`), `W₁` remark | `abs_integral_lipschitz_sum_sub_gaussianReal_le`, `wassersteinEDist_one_map_sum_gaussianReal_le`, `mul_abs_integral_abs_weighted_sum_sub_sqrt_two_div_pi_le` |
| `BilinearConcentration.lean` | Lemma 3.4 (`l.concentration`), Lemma 3.5 (`l.concentration.2`) | `integral_abs_sum_abs_linear_sub_mean_rpow_le`, `exists_const_concentration_sum_rpow` |
| `ProductSplitting.lean` | Sections 2–6 infrastructure | `indepFun_randomMatrixProd_init_last`, `indepFun_first_randomMatrixProd_tail`, Rosenthal/von Bahr–Esseen helpers |
| `ProductMoments.lean` | Proposition 1.1 (`p.one.matrix`), Section 2 (`s.one.mat`), Proposition 3.3 (`p.moment.entries`, `e.var.identity`), Proposition 3.6 (`p.concentration.2`) | `tendsto_one_matrix_linfty_opNorm_inProb`, `exists_const_moment_randomMatrixProd_entry`, `integral_sq_randomMatrixProd_entry`, `exists_const_concentration_row_sq_randomMatrixProd` |
| `SingleMatrixOptimality.lean` | Section 1 optimality remark (`matrix_norms.tex` L240–244) | `exists_iid_pareto_moment_sub_two_mul_norm_tendsto_zero`, `exists_iid_pareto_moment_sub_two_mul_not_tendstoInMeasure`, `exists_iid_centered_matrices_not_bigO_norm_div_tendsto_zero` |
| `ProductFluctuation.lean` | Lemma 3.7 (`l.fluct.alpha`, `e.fluct.alpha`) | `exists_const_posPart_sq_row_rpow_randomMatrixProd` |
| `MomentOptimality.lean` | Proposition 3.8 (`p.optim.moment`) | `exists_iid_centered_matrices_moment_four_sub_ten_mul_norm_mul_tendsto_zero` |
| `ProductColRowConcentration.lean` | Lemma 4.1 (`l.concentr.1A1.1`), Lemma 4.2 (`l.concentr.1A1.2`) | `memLp_colSum_randomMatrixProd`, `exists_const_colSum_rpow_randomMatrixProd`, `exists_const_rowSum_rpow_randomMatrixProd`, `exists_const_colSum_sq_concentration_randomMatrixProd`, `exists_const_rowSum_sq_concentration_randomMatrixProd` |
| `CenteredProducts.lean` | Theorem 1.4 (`t.centered`) | `tendstoInProbBalanced_centered_randomMatrixProd_opNorm`, `tendstoInProbBalanced_centered_randomMatrixProd_opNorm_of_forall_memLp_four_mul`, `exists_gaussian_randomMatrixProd_witness` |
| `OnesSandwichSum.lean` | Theorem 1.8 (`t.sum`), Section 4 (`s.sum`) | `tendstoInDistribution_sum_randomMatrixProd_gaussianReal`, `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_gaussianReal` |
| `LeftOnesProducts.lean` | Proposition 5.1 (`p.1A`), Theorem 1.6 (`t.1P`, `e.1P`) | `tendstoInProbBalanced_ones_mul_single_opNorm`, `tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm_fun`, `tendstoInProbBalanced_ones_mul_randomMatrixProd_opNorm`, `exists_gaussian_leftOnes_randomMatrixProd_witness` |
| `RightOnesTruncation.lean` | Step 1 of Proposition 6.1 (`p.A1`) | `rowSupNorm`, `truncFn`, `tailFn`, `barB`, `centTailB`, `centTailB_row_fourth_moment_le` |
| `RightOnesCGF.lean` | Step 2 & factorization of Proposition 6.1 (`p.A1`) | `barB_props`, `psiB`, `psiB_approx`, `integral_prod_of_iIndepFun_bdd`, `exists_N_row_mgf_cgf_approx` |
| `RightOnesModerateDeviation.lean` | Proposition 6.1 (`p.A1`, `e.A1.ass.a`, `e.A1.ass.b`, `e.A1`), Remark 6.2 (`r.random.coefs`) | `exists_eta_max_abs_weighted_rowSum_prob_le`, `tendstoInProbBalanced_max_abs_weighted_rowSum`, `exists_eta_max_abs_random_weighted_rowSum_prob_le`, `tendstoInProbBalanced_max_abs_random_weighted_rowSum` |
| `RightOnesProducts.lean` | Theorem 1.9 (`t.P1`, `e.P1`), iterated Lemma 1.11 (`l.decomp`) | `tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm_fun`, `tendstoInProbBalanced_randomMatrixProd_mul_ones_opNorm`, `exists_gaussian_rightOnes_randomMatrixProd_witness`, `altOnesProd`, `linfty_opNorm_altOnesProd` |

## Formalization Notes

Source: Jean-Christophe Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of products of random matrices with iid entries* (`arXiv:2502.06711`, `matrix_norms.tex`).
