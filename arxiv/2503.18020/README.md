# A New Perspective on Eigenvalues and Eigenvectors of Bicomplex Linear Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2503.18020` (*A New Perspective on Eigenvalues and Eigenvectors of Bicomplex Linear Operators*, by Anjali, Akhil Prakash, Amita, and Prabhat Kumar), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A New Perspective on Eigenvalues and Eigenvectors of Bicomplex Linear Operators*
- **Author(s)**: Anjali, Akhil Prakash, Amita, Prabhat Kumar
- **Copyright**: Copyright © 2025 Anjali, Akhil Prakash, Amita, Prabhat Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18020 (`arXiv:2503.18020v1`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carrier

- **Scope**: Formalizes Sections 1–4 of the compiled LaTeX source (`main.tex`, prior to `\end{document}`), including all definitions, propositions, theorems, corollaries, examples, remarks, and Open Problem 4.1 (together with a counterexample settling Open Problem 4.1 negatively for every `n ≥ 1`).
- **Carrier**: Built on the canonical bicomplex algebra `Multicomplex ℝ 2` (`PaperLib.Algebra.Multicomplex.Idempotent`) over `ℂ`, with `ℂ₂^n` realized as `Fin n → Multicomplex ℝ 2` and `L₁^{nm}`, `L₂^{nm}` realized as `ℂ`-linear maps `LinearMap`.
- **Axioms**: Every declaration is proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Preliminaries and Notations) | `Papers/arxiv_2503_18020/Preliminaries.lean` | `Bicomplex`, `e₁`, `e₂`, `principalIdeal₁`, `principalIdeal₂`, `isSingular_iff_mem_union`, `idemProdVec`, `idemProdMat`, `mem_idemProdMat_iff`, `idemProdOp`, `finrank_L₁`, `finrank_L₂`, `finrank_bicomplexMatrix`, `idemOp`, `idemOpSubspace`, `finrank_idemOpSubspace`, `matrixEquivIdemOp`, `matrixEquivIdemOp_apply`, `idemOp_add`, `idemOp_smul`, `ker_idemOp`, `range_idemOp` |
| Section 2 (Eigenvalues and eigenvectors of `e₁ T₁ + e₂ T₂`) | `Papers/arxiv_2503_18020/Eigenvalues.lean` | `IsNonSingularVec`, `IsSingularVec`, `example_singularVec`, `vec_ne_zero_iff`, `IsEigenvalue`, `IsEigenvector`, `IsModEigenvalue`, `IsModEigenvector`, `example26_eigenvector`, `example26_modEigenvector`, `example26_not_eigenvector`, `isSingularOp_idemOp_iff`, `smulOp`, `smulOp_idemOp`, `isSingularOp_sub_idemOp_iff`, `isSingularOp_sub_complex_idemOp_iff` |
| Section 3 (Eigenvalue vs modified eigenvalue sets and eigenspaces) | `Papers/arxiv_2503_18020/Eigenvalues.lean` | `isModEigenvalue_iff_isSingularOp`, `isEigenvalue_iff_isSingularOp`, `modEigenvalueSet`, `eigenvalueSet`, `idemProdComplex`, `idemProdComplex_eigenvalueSet_subset`, `example26_ssubset`, `isEigenvalue_idemOp_iff`, `mem_modEigenvalueSet_idemOp_iff`, `exists_modEigenvalue_iff_exists_eigenvalue`, `modEigenvalue_of_eigenvalue_left`, `modEigenvalue_of_eigenvalue_right`, `modEigenvalueSet_idemOp_eq`, `idemProdComplex_eigenvalueSet_ssubset`, `eigenspace`, `modEigenspace`, `modEigenspace_eq_left`, `modEigenspace_left_singular_and_eq`, `modEigenspace_eq_right`, `modEigenspace_right_singular_and_eq`, `modEigenspace_eq_both` |
| Section 4 (Open Problem 4.1) | `Papers/arxiv_2503_18020/Eigenvalues.lean` | `Problem4_1`, `disjoint_modEigenspace_iff`, `not_problem4_1` |
