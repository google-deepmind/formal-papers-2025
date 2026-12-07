# A Note on the Conditions for COS Convergence (`arXiv:2512.02745v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qinling Wang, Xiaoyu Shen, and Fang Fang, *"A Note on the Conditions for COS Convergence"* (`arXiv:2512.02745v1`), inside `namespace Papers.arxiv_2512_02745`.

All definitions, intermediate inequalities, propositions, theorems, corollaries, and mathematical remarks in `main.tex` are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

## Formalization Notes

**Authors**: Qinling Wang, Xiaoyu Shen, Fang Fang
**Source**: *A Note on the Conditions for COS Convergence*, `arXiv:2512.02745v1` (https://arxiv.org/abs/2512.02745)

None.

## Source & Attribution

- **Title**: *A Note on the Conditions for COS Convergence*
- **Author(s)**: Qinling Wang, Xiaoyu Shen, Fang Fang
- **Copyright**: Copyright © 2025 Qinling Wang, Xiaoyu Shen, Fang Fang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.02745 (`arXiv:2512.02745v1`); arXiv q-fin.CP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Canonical Shared Carriers

The paper analyzes the truncation error of the Fang–Oosterlee Fourier-cosine (`COS`) density approximation method in one and multiple dimensions, relaxing classical moment conditions to weighted $L^2$ moments $\int_{\mathbb{R}^d} |x|^p |f(x)|^2\,dx < \infty$ with $p > d$ so as to cover heavy-tailed laws such as Student-$t$ distributions with arbitrarily small degrees of freedom $\nu > 0$.

Results are stated on canonical upstream carriers across `Mathlib`, `TauCeti`, and `PaperLib`:
- Function spaces and characteristic functions: `MeasureTheory.Integrable`, `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm`, `MeasureTheory.charFun`, and Euclidean spaces `EuclideanSpace ℝ (Fin d)`.
- Cosine orthonormal basis on $(0,1)^d$: `SpectralBarron.cosineHilbertBasis` and `SpectralBarron.normCosineMode` (`PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis`).
- Riemann zeta function and lattice sums: `riemannZeta` and `ZLattice.summable_norm_rpow`.
- Univariate and multivariate Student-$t$ distributions: `TauCeti.Probability.studentTPDFReal`, `TauCeti.Probability.multivariateTPDFReal`, and `ProbabilityTheory.isoStudentTPDFReal`.

## Module Map

- [`Papers/arxiv_2512_02745.lean`](Papers/arxiv_2512_02745/): Umbrella module exporting the complete formalization.
- [`Papers/arxiv_2512_02745/CosMethod1D.lean`](Papers/arxiv_2512_02745/CosMethod1D.lean) (Section 2): Exact and characteristic-function-approximated cosine coefficients (`cosExactCoeff`, `cosCharApproxCoeff`), truncated COS expansion (`cosApproxTrunc`), Definition 1 (`cosTailEnergy1D`, `SummableCosTailEnergy1D`, `IsCosAdmissible1D`, and `ℝ≥0∞`-guarded `isCosAdmissible1D_iff_ennreal`), and 1D interval cosine Parseval bounds (`tsum_cos_sq_le_two_mul_setIntegral_sq`, `tsum_cos_shift_sq_le_two_mul_setIntegral_sq`).
- [`Papers/arxiv_2512_02745/CosConvergence1D.lean`](Papers/arxiv_2512_02745/CosConvergence1D.lean) (Section 2, Theorem 1): $L^2(\mathbb{R})$ convergence of the truncated COS approximation as $N \to \infty$ followed by $L \to \infty$ (`cosApproxTrunc_L2_error_isBoundedUnder`, `cosApproxTrunc_tendsto_L2_of_isCosAdmissible1D`, `cosApproxTrunc_tendsto_eLpNorm_two_of_isCosAdmissible1D`).
- [`Papers/arxiv_2512_02745/MomentBound1DTail.lean`](Papers/arxiv_2512_02745/MomentBound1DTail.lean) (Section 3, Proposition 1 tail blocks): Uniform $2L$-block decomposition (`cosPosTailIntegral`, `cosNegTailIntegral`, `cosTailBlock`, `hasSum_cosTailBlock_integral`), real Riemann zeta series (`re_riemannZeta_eq_tsum_inv_rpow`), block-index convexity bound (`nat_rpow_le_half_div_rpow_add_one`), weighted Cauchy–Schwarz (`cosPosTailIntegral_sq_le_zeta_mul_tsum`), and positive/negative tail Parseval estimates (`tsum_cosPosTailIntegral_sq_le`, `tsum_cosNegTailIntegral_sq_le`).
- [`Papers/arxiv_2512_02745/MomentBound1D.lean`](Papers/arxiv_2512_02745/MomentBound1D.lean) (Section 3, Proposition 1 & Corollary 1): Main 1D moment bound (`cosTailEnergy1D_le_mainBound`), tail-sensitive and uniform $L^{-p}$ rate bounds (`cosTailEnergy1D_le_tailRate`, `cosTailEnergy1D_le_uniformRate`), $O(L^{-p})$ and $2\zeta(p)L^{-p}\int |x|^p f(x)^2\,dx + o(L^{-p})$ asymptotics (`cosTailEnergy1D_isBigO_rpow_neg`, `cosTailEnergy1D_le_two_mul_zeta_add_isLittleO`), 1D COS-admissibility (`isCosAdmissible1D_of_moment_bound`), and Corollary 1 for bounded nonnegative densities with finite $(1+\varepsilon)$-moments (`isCosAdmissible1D_of_bounded_moment`, `cosTailEnergy1D_le_of_bounded_moment`).
- [`Papers/arxiv_2512_02745/Examples1D.lean`](Papers/arxiv_2512_02745/Examples1D.lean) (Section 3, Remark 1): Smooth probability density counterexample with finite first and second moments that fails to lie in $L^2(\mathbb{R})$ (`exists_smooth_pdf_finite_first_second_moment_not_memLp_two`), COS-admissibility and $L^2$ COS convergence for every Student-$t(\nu)$ density with $\nu > 0$ (`isCosAdmissible1D_studentTPDFReal`, `cosApproxTrunc_studentTPDFReal_tendsto_L2`), and failure of the classical $p = 2$ condition when $0 < \nu \le 1/2$ (`not_integrable_sq_mul_studentTPDFReal_sq_of_le_half`).
- [`Papers/arxiv_2512_02745/MultidimCosDefs.lean`](Papers/arxiv_2512_02745/MultidimCosDefs.lean) (Section 4 definitions): Symmetric and lattice-shifted cubes and rectangular boxes (`symmCube`, `latticeCube`, `rectSymmBox`, `rectLatticeBox`), $d$-dimensional tail cosine energy and COS-admissibility (`cosTailEnergy`, `SummableCosTailEnergy`, `IsCosAdmissible`, `isCosAdmissible_iff_ennreal`, `cosTailEnergyRect`), $d = 1$ consistency (`cosTailEnergy_one_comp`, `isCosAdmissible_one_comp_iff`), and lattice zeta constants $S_{d,p}$ and $C_{d,p}$ (`latticeZetaSum`, `cosMomentConst`, `summable_latticeZetaSum`, `cosMomentConst_pos`).
- [`Papers/arxiv_2512_02745/MultidimParseval.lean`](Papers/arxiv_2512_02745/MultidimParseval.lean) (Section 4 lattice tiling & Parseval): Measure-disjoint lattice box tiling of $\mathbb{R}^d \setminus \prod_i [-L_i, L_i]$ (`hasSum_setIntegral_rectLatticeBox`, `hasSum_setIntegral_latticeCube`) and multidimensional cosine Parseval bounds with factor $2^d$ (`tsum_cos_rectLatticeBox_sq_le`, `tsum_cos_latticeCube_sq_le`).
- [`Papers/arxiv_2512_02745/MultidimMomentBound.lean`](Papers/arxiv_2512_02745/MultidimMomentBound.lean) (Section 4, Proposition 2 & Remark 2): Cube geometry bounds (`norm_bounds_on_latticeCube`, `norm_zVec_rpow_le_on_latticeCube`), weighted lattice Cauchy–Schwarz (`sq_setIntegral_compl_symmCube_cos_le`), Proposition 2 moment bound, $O(L^{-p})$ rate, and $d$-dimensional COS-admissibility (`cosTailEnergy_le_of_moment`, `cosTailEnergy_isBigO_of_moment`, `isCosAdmissible_of_moment`), and Remark 2 extension to general rectangular truncation domains (`cosTailEnergyRect_le_of_moment`, `cosTailEnergyRect_isBigO_of_moment`, `tendsto_cosTailEnergyRect_of_moment`).
- [`Papers/arxiv_2512_02745/MultidimExamples.lean`](Papers/arxiv_2512_02745/MultidimExamples.lean) (Section 4, Remark 3): $d$-dimensional COS-admissibility and polynomial tail decay for general positive-definite and isotropic multivariate Student-$t$ densities (`isCosAdmissible_multivariateTPDFReal`, `isCosAdmissible_isoStudentTPDFReal`), heavy-tailed sharpness for $0 < \nu \le 1/2$ at $p = d + 1$ (`not_integrable_norm_rpow_mul_multivariateTPDFReal_sq_of_le_half`), and an explicit bivariate non-diagonal witness (`exists_bivariate_heavyTail_studentT_cosAdmissible`).
