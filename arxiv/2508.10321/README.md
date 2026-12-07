# Random Operator-Valued Kernels and Moment Dilations (`arXiv:2508.10321v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James Tian, *Random Operator-Valued Kernels and Moment Dilations* (`arXiv:2508.10321v1`, compiled source `sdilation.tex`).

## Formalization Notes

All compiled definitions, remarks, propositions, theorems, and corollaries in James Tian, *Random Operator-Valued Kernels and Moment Dilations* (`arXiv:2508.10321v1`, `sdilation.tex`) were verified and formalized faithfully as stated, with the following harmless source-typography clarifications:
- In Remark 4, the sesquilinear kernel form uses `overline{W^\circ_s(a)} W^\circ_t(b)` (correcting the duplicate `s` subscript `W^\circ_s(b)` in the source equation for `⟨a, k(ω, s, t) b⟩` and the missing index `a_i` in the Gram sum).
- In Proposition 6, the empirical kernel convergence `k̄_m(·, s, t) → K(s, t)` is proved in operator norm (`tendsto_empiricalKernel_ae`), which immediately implies simultaneous almost-sure convergence in the weak operator topology (`tendsto_inner_empiricalKernel_ae`, with a single null set independent of `a, b`).

## Source & Attribution

- **Title**: *Random Operator-Valued Kernels and Moment Dilations*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2025 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10321 (`arXiv:2508.10321v1`, version `arXiv:2508.10321v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2508_10321/` reside inside `namespace Papers.arxiv_2508_10321`, are proved without `sorry`, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In Section 3 (`MomentDilation.lean`), Theorem 8 invokes the proved Sz.-Nagy unitary dilation theorem `OperatorDilation.szNagy_unitary_dilation` from `PaperLib.Analysis.OperatorDilation.HerglotzNaimark` (which likewise depends only on standard Lean axioms).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_10321/Defs.lean` | Positive definite operator-valued kernels `IsPDKernel`, random p.d. kernels `IsRandomPDKernel`, mean kernel `meanKernel`, trace-class predicate `IsTraceClass`, moment kernel `momentKernel`, shift kernel `shiftKernel`, and moment dilation `AdmitsMomentDilation` (Definitions 1 & 7). |
| `Papers/arxiv_2508_10321/RandomKernels.lean` | Mean kernel positivity (`IsRandomPDKernel.isPDKernel_meanKernel`, Theorem 2 forward direction), mean-zero indefinite perturbation counterexample (`exists_isRandomPDKernel_not_ae_isPDKernel`, Subsection 2.1), and empirical random kernels with operator-norm and weak operator convergence (`isRandomPDKernel_empiricalKernel`, `tendsto_empiricalKernel_ae`, `tendsto_inner_empiricalKernel_ae`, Proposition 6). |
| `Papers/arxiv_2508_10321/GaussianProduct.lean` | Infinite product of standard real Gaussian measures `stdGaussianProduct` and `L^2` orthogonality of finite linear combinations (`integral_inner_finsetSum_coord`, `integral_norm_sq_finsetSum_coord`). |
| `Papers/arxiv_2508_10321/GaussianSeries.lean` | `L^2`-convergent orthogonal Gaussian series `gaussianSeriesLp` and proof that its real-scalar projections form a `ProbabilityTheory.IsGaussianProcess` (`isGaussianProcess_gaussianSeries`). |
| `Papers/arxiv_2508_10321/GaussianFactorization.lean` | Hilbert–Schmidt criterion `isHilbertSchmidt_kerFun_iff_isTraceClass`, Gaussian process realization of trace-class p.d. kernels (`exists_gaussianProcess_of_isPDKernel_isTraceClass`, Theorem 2 converse), and trace-class necessity with `tr(K(s, s)) = 𝔼‖W_s‖^2` (`exists_gaussianProcess_meanKernel_rankOne_iff_isTraceClass`, Corollary 3). |
| `Papers/arxiv_2508_10321/CylindricalAndTruncation.lean` | Isonormal Gaussian process `isonormalGaussian`, cylindrical Gaussian sesquilinear forms `cylindricalKernelForm`, non-radonification counterexample on `ℓ^2(ℕ)` (`not_exists_boundedOperator_cylindrical_id_ellTwoNat`, Remark 4), and finite-rank Gaussian truncations with weak operator convergence and `L^2` divergence (`tendsto_inner_meanKernel_finiteRankRandomKernel`, `not_tendsto_finiteRankGaussianApprox_of_not_isTraceClass`, Remark 5). |
| `Papers/arxiv_2508_10321/MomentDilation.lean` | Positive definiteness of moment kernels (`isPDKernel_momentKernel`), cyclic dilation equivalence (`admitsMomentDilation_with_subspace_ineq_iff`), shift inequality sufficiency (`admitsMomentDilation_of_shiftKernel_le`, Theorem 8), and unitary dilation characterization (`admitsMomentDilation_with_id_iff_shift_invariant`, Corollary 9). |
| `Papers/arxiv_2508_10321/MeanSquareVonNeumann.lean` | Mean-square von Neumann inequality for contractions (`admitsMomentDilation_of_ae_norm_le_one`, `meanSquare_vonNeumann_inequality`, `meanSquare_vonNeumann_operator_ineq`, Proposition 10) and moment bound without moment dilation (`integral_norm_sq_apply_le_of_admitsMomentDilation`, `exists_integral_norm_sq_apply_le_not_admitsMomentDilation`, Corollary 11). |

## Source Correspondence (`sdilation.tex`)

| Paper Item | Location (`sdilation.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| Definition 1 (`pd(X, H)`, `rpd(Ω, X, H)`, `𝔼[k]`) | lines 233–237 | `IsPDKernel`, `IsRandomPDKernel`, `meanKernel`, `IsRandomPDKernel.of_ae_isPDKernel` |
| Theorem 2 (`thm:rpd`, characterization & Gaussian realization) | lines 239–255 | `IsRandomPDKernel.isPDKernel_meanKernel`, `isHilbertSchmidt_kerFun_iff_isTraceClass`, `exists_gaussianProcess_of_isPDKernel_isTraceClass` |
| Corollary 3 (trace-class necessity & `tr(K(s,s)) = 𝔼‖W_s‖^2`) | lines 315–326 | `isTraceClass_diag_of_meanKernel_rankOne`, `operatorTrace_diag_eq_integral_norm_sq_of_meanKernel_rankOne`, `exists_gaussianProcess_meanKernel_rankOne_iff_isTraceClass` |
| Remark 4 (cylindrical form & non-radonification on `ℓ^2(ℕ)`) | lines 338–365 | `isonormalGaussian`, `cylindricalGaussian`, `cylindricalKernelForm`, `integral_cylindricalKernelForm`, `cylindricalKernelForm_gram_nonneg`, `not_isTraceClass_id_ellTwoNat`, `not_exists_gaussianProcess_id_ellTwoNat`, `not_exists_boundedOperator_cylindrical_id_ellTwoNat` |
| Remark 5 (finite-rank truncations & WOT vs `L^2` convergence) | lines 367–393 | `finiteRankGaussianApprox`, `finiteRankRandomKernel`, `isGaussianProcess_finiteRankGaussianApprox`, `inner_meanKernel_finiteRankRandomKernel`, `tendsto_inner_meanKernel_finiteRankRandomKernel`, `not_tendsto_finiteRankGaussianApprox_of_not_isTraceClass` |
| Subsection 2.1 (mean-zero indefinite perturbation) | lines 396–417 | `exists_isRandomPDKernel_not_ae_isPDKernel` |
| Proposition 6 (`prop:6`, empirical random kernels & SLLN) | lines 416–446 | `empiricalKernelFin`, `isRandomPDKernel_empiricalKernelFin`, `meanKernel_empiricalKernelFin`, `empiricalKernel`, `isRandomPDKernel_empiricalKernel`, `meanKernel_empiricalKernel`, `tendsto_empiricalKernel_ae`, `tendsto_inner_empiricalKernel_ae` |
| Definition 7 (`def:7`, moment kernel, shift kernel, moment dilation) | lines 463–479 | `momentKernel`, `shiftKernel`, `AdmitsMomentDilation`, `moment_eq_of_momentDilation` |
| Theorem 8 (`thm:8`, existence of moment dilations) | lines 520–546 | `isPDKernel_momentKernel`, `dilationCyclicSubspace`, `admitsMomentDilation_with_subspace_ineq_iff`, `admitsMomentDilation_of_shiftKernel_le` |
| Corollary 9 (unitary dilation when `S_T = K_T`) | lines 637–644 | `shiftKernel_eq_of_projection_eq_one`, `admitsMomentDilation_with_id_iff_shift_invariant` |
| Proposition 10 (mean-square von Neumann inequality) | lines 668–683 | `admitsMomentDilation_of_ae_norm_le_one`, `norm_aeval_unitary_le_sSup_circle`, `meanSquare_vonNeumann_inequality`, `meanSquare_vonNeumann_operator_ineq` |
| Corollary 11 (second-moment bound vs moment dilation) | lines 698–704 | `integral_norm_sq_apply_le_of_admitsMomentDilation`, `exists_integral_norm_sq_apply_le_not_admitsMomentDilation` |
