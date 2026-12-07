# Formalization of `arXiv:2504.12604v1`: Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, constructions, lemmas, propositions, theorems, corollaries, and examples from Zhiyong Zheng, Fengxia Liu, and Kun Tian, *Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function* (`arXiv:2504.12604v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function*
- **Author(s)**: Zhiyong Zheng, Fengxia Liu, Kun Tian
- **Copyright**: Copyright © 2025 Zhiyong Zheng, Fengxia Liu, Kun Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12604 (`arXiv:2504.12604v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- Every compiled definition, lemma, proposition, theorem, corollary, and worked construction in `main.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Linear codes over $\mathbb{Z}_k$ and their Euclidean duals are modeled using `TauCeti.LinearCode (ZMod k) (Fin n)` and `Submodule.euclideanDual`, while Construction A lattices $\Gamma_C = \frac{1}{\sqrt{k}}\rho^{-1}(C)$ are modeled as $\mathbb{Z}$-submodules of `EuclideanSpace ℝ (Fin n)` equipped with `IsZLattice ℝ`, `ZLattice.covolume`, `ZLattice.dual`, `ZLattice.thetaSeries`, and `ModularForm 𝒮ℒ (n / 2)`.
- In Section V, the 1-dimensional cyclotomic weight-enumerator factorization (`cyclotomicThetaLattice_eq_completeWeightEnum`, `theorem4_cyclotomic_theta_eq_completeWeightEnum`) holds for every linear code $C \subseteq \mathbb{F}_p^n$, while self-orthogonality ($C \subseteq C^{\bot}$) yields integrality of $\mathrm{Tr}_{K^+/\mathbb{Q}}(x\bar{x}/p)$ (`trace_maxReal_cyclotomicNormForm_mem_int_of_isSelfOrthogonal`) and $1$-periodicity of $\vartheta_{\Gamma_C}(z)$ (`cyclotomicThetaLattice_vadd_one`).
- For the higher-dimensional cyclotomic theta functions (`cyclotomicMultiCosetTheta`, `cyclotomicMultiThetaLattice`, `theorem5_1_cyclotomic_multiTheta`), the twisted trace $\mathrm{Tr}_{K/\mathbb{Q}}(z x\bar{x}/p)$ is indexed by $z : (K \hookrightarrow \mathbb{C}) \to \mathbb{H}$ (`p - 1` upper half-plane components), while the comparison with $\mathrm{Tr}_{K^+/\mathbb{Q}}$ over the maximal real subfield $K^+ = \mathbb{Q}(\zeta_p + \zeta_p^{-1})$ (`(p - 1) / 2` embeddings) is established for conjugate-symmetric parameters $z(\bar{\sigma}) = z(\sigma)$ (`pi_mul_I_mul_twistedTrace_eq_two_mul_realTwistedTrace_of_conj_symm`, `cyclotomicMultiThetaLattice_lift_maxReal`).

## Module Map

| Module | Source section & items | Key declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2504_12604.Defs` | Section II, Definitions 1–5 & 7, Remark 1 (`main.tex:175-221, 374-386, 428-446`) | `codeInner`, `dualCode`, `IsSelfOrthogonal`, `IsSelfDual`, `euclideanWeight`, `IsDoublyEven`, `IsTypeII`, `constructionALattice`, `completeWeightEnum`, `symmWeightEnumOdd`, `symmWeightEnumEven`, `cosetTheta` |
| `Papers.arxiv_2504_12604.LatticeTheta` | Section II, Propositions 1–3, Definition 6, Example 1; Section III, Lemma 2 (`main.tex:224-365, 450-468`) | `lemma2_covolume_codeLift`, `covolume_constructionALattice`, `prop1_selfOrthogonal_iff_isIntegral`, `prop1_doublyEven_iff_isEven`, `prop1_selfDual_iff_isUnimodular`, `example1_typeII_code`, `prop3_thetaSeries_neg_inv`, `modularForm_levelOne_iff_def6`, `prop2_eight_dvd_length`, `prop2_modularForm` |
| `Papers.arxiv_2504_12604.MacWilliams1D` | Section I & Section III, Lemmas 1 & 3, Theorems 1–2, Corollary 1 (`main.tex:90-99, 388-557`) | `lemma1_cosetTheta_neg_inv`, `lemma3_dual_constructionALattice`, `theorem1_thetaSeries_constructionALattice`, `theorem2_completeWeightEnum_macWilliams`, `corollary1_selfDual_completeWeightEnum` |
| `Papers.arxiv_2504_12604.SymmetrizedWeight` | Section I (`main.tex:84`) & Section III, Corollary 2 (`main.tex:561-602`) | `completeWeightEnum_macWilliams_poly`, `corollary2_symmWeightEnumOdd_macWilliams`, `corollary2_symmWeightEnumEven_macWilliams` |
| `Papers.arxiv_2504_12604.GenusG` | Section I & Section IV, Definition 8, Theorem 3 (`main.tex:124-128, 609-674`) | `genusGWeight`, `completeWeightEnumGenusG`, `matrixAct`, `macWilliamsMatrixGenusG`, `genusGFourier`, `finite_poisson_summation_genusG`, `theorem3_completeWeightEnumGenusG_macWilliams` |
| `Papers.arxiv_2504_12604.CyclotomicTheta` | Section I & Section V, Theorem 4 & Equation `(5.1)` (`main.tex:130-165, 677-741`) | `cyclotomicPrimeIdeal`, `cyclotomicQuotEquivZMod`, `cyclotomicCodeLattice`, `cyclotomicNormForm`, `cyclotomicCosetTheta`, `cyclotomicThetaLattice`, `theorem4_cyclotomic_theta_eq_completeWeightEnum`, `theorem5_1_cyclotomic_multiTheta` |
| `Papers.arxiv_2504_12604` | Umbrella export | Re-exports all modules above |
