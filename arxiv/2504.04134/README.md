# Spectra and Eigenspaces of Non-Normal Cayley Graphs (`arXiv:2504.04134v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every definition, theorem, corollary, and remark in Section 2 and Section 3 of Yang Chen and Xuanrui Hu, *Spectra and eigenspaces of non-normal Cayley graphs* (`main.tex`, `arXiv:2504.04134v1`), built strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjectural assumptions.

## Source & Attribution

- **Title**: *Spectra and eigenspaces of non-normal Cayley graphs*
- **Author(s)**: Yang Chen, Xuanrui Hu
- **Copyright**: Copyright © 2026 Yang Chen, Xuanrui Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04134 (`arXiv:2504.04134v1`); DOI: https://doi.org/10.1016/j.disc.2025.114666; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Covers all compiled mathematical definitions, constructions, Theorem 2.1, normal Cayley spectral and eigenspace formulas, coset-transversal block decompositions, Theorem 3.1 (together with its external `K ⋊[φ] H` specialization), Remark 3.2, Corollary 3.3 (together with canonical `SplitMetacyclicGroup` specializations), Remark 3.4, and Remark 3.5, plus concrete non-abelian witnesses on $S_3$, $S_4$, $D_4$, and $F_{20}$. Section 1 is an informal historical overview.

## Module Map

- [ColorGraph.lean](Papers/arxiv_2504_04134/ColorGraph.lean): `ColorGraph`, adjacency matrices, vertex-equivalence spectral transport, Cayley color graphs `ColorGraph.cayley`, and the left-regular Fourier transpose identity $\mathrm{adj}(\Gamma(G; \alpha)) = (\hat{\alpha}(\rho_{\mathrm{reg}}))^T$.
- [CayleyGraphBridge.lean](Papers/arxiv_2504_04134/CayleyGraphBridge.lean): Bridges between `ColorGraph.cayley`, `Digraph` (`Digraph.rightCayley`, `Digraph.rightCayleyIsoCayleyInv`, `Digraph.cayley`), `SimpleGraph.rightCayley` and `SimpleGraph.mulCayley` (`ColorGraph.ofDigraph_rightCayley`, `ColorGraph.ofSimpleGraph_rightCayley`), connectivity/generation equivalences (`isStronglyConnected_digraph_rightCayley_iff`, `connected_rightCayley_iff`), and conjugacy-invariance characterizations for normal Cayley graphs.
- [CosetBlock.lean](Papers/arxiv_2504_04134/CosetBlock.lean): Left-transversal coset-block decomposition $\{ \mathrm{adj}(\Gamma(K; \beta_{h_1, h_2})) \}$ via `Subgroup.IsComplement` and `Matrix.comp`, Kronecker block expansions, and $S_3$ non-normal and coset-block witnesses.
- [NormalCayleySpectrum.lean](Papers/arxiv_2504_04134/NormalCayleySpectrum.lean): Unitary Peter–Weyl diagonalization (`thm21_toMatrix_fourierTransform_leftRegular`, `thm21_enumerated`), Schur's class-function homothety, and explicit eigenvalues and eigenspaces for class-function and normal Cayley graphs.
- [SplitExtensionSpectrum.lean](Papers/arxiv_2504_04134/SplitExtensionSpectrum.lean): Split-extension weight invariance (`IsSplitExtWeight`), slice-weight conjugacy reductions, Kronecker diagonalization (`thm31`), external `K ⋊[φ] H` theorems, Remark 3.2 $S_4$ counterexample and abelian sufficiency (`rem32`), and a $D_4$ non-normal Cayley witness.
- [MetacyclicCayley.lean](Papers/arxiv_2504_04134/MetacyclicCayley.lean): Cyclic 1D unitary irreps and discrete Fourier vectors, Corollary 3.3 (`col33`) deduced from Theorem 3.1, specialization to `SplitMetacyclicGroup`, Remark 3.4 (`rem34`) general construction and non-normality proof, and a 20-vertex $F_{20} = C_5 \rtimes C_4$ witness.
- [FactorizationRemarks.lean](Papers/arxiv_2504_04134/FactorizationRemarks.lean): Remark 3.5 (`rem35`) internal Zappa–Szép factorizations (`Subgroup.IsComplement'`, `ZappaSzepProduct`, `MatchedPair`), non-normal Cayley constructions on Zappa–Szép products (including a non-semidirect $S_4$ witness), and non-normal Cayley graphs from composition series on $S_3$ and $S_4$.
- Shared representation-theoretic infrastructure in `PaperLib`: `PaperLib.RepresentationTheory.Character.RegularFourier` and `PaperLib.RepresentationTheory.Character.WalkSpectrum` (together with `SplitMetacyclic`, `ZappaSzep`, and `JordanHolder`).

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Primary Lean Declarations (`Papers.arxiv_2504_04134`) |
| :--- | :--- |
| Color graph, `adj(Γ)`, spectrum (`lines 82–84`) | `ColorGraph`, `ColorGraph.adjMatrix`, `ColorGraph.spectrum_adjMatrix_comap_equiv` |
| Cayley color graph, digraph, simple graph (`lines 84–85`) | `ColorGraph.cayley`, `Digraph.rightCayley`, `ColorGraph.ofDigraph_rightCayley`, `isStronglyConnected_digraph_rightCayley_iff`, `ColorGraph.ofSimpleGraph_rightCayley`, `connected_rightCayley_iff` |
| Group algebra Fourier transform, `(α̂(ρ_reg))^T` (`lines 86–92`) | `ColorGraph.adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform`, `ColorGraph.adjMatrix_cayley_eq_sum_smul_transpose` |
| Theorem 2.1 (`thm21`, `lines 94–101`) | `irrepMatrixCol`, `peterWeylMatrix`, `thm21_toMatrix_fourierTransform_leftRegular`, `thm21_enumerated` |
| Class functions, normal Cayley spectrum & eigenspaces (`lines 103–116`) | `fourierTransform_mem_classFunction_eq_smul_id`, `classEigenvalue`, `spectrum_adjMatrix_cayley_of_mem_classFunction`, `eigenspace_adjMatrix_cayley_of_mem_classFunction`, `normalCayley_spectrum_and_eigenspace` |
| Left-transversal block matrix (`lines 120–124`) | `ColorGraph.cosetBlockWeight`, `ColorGraph.adjMatrix_cayley_reindex_isComplement`, `ColorGraph.adjMatrix_cayley_reindex_ordered` |
| Theorem 3.1 (`thm31`, `lines 125–171`) | `IsSplitExtWeight`, `peterWeylMatrix_kronecker_diagonalize_of_isSplitExtWeight`, `spectrum_adjMatrix_cayley_of_isSplitExtWeight`, `eigenspace_adjMatrix_cayley_of_isSplitExtWeight`, `spectrum_adjMatrix_cayley_semidirectProduct`, `eigenspace_adjMatrix_cayley_semidirectProduct` |
| Remark 3.2 (`rem32`, `lines 173–177`) | `perm_fin_four_rem32_not_isConj`, `exists_classFunction_perm_fin_four_not_isSplitExtWeight`, `isSplitExtWeight_of_mem_classFunction_of_comm`, `dihedralFour_semidirect_cayley_witness` |
| Corollary 3.3 (`col33`, `lines 179–187`) | `metacyclicConnSet`, `metacyclicEigenvalue`, `metacyclicEigenvector`, `spectrum_adjMatrix_cayley_metacyclicConnSet`, `eigenspace_adjMatrix_cayley_metacyclicConnSet`, `splitMetacyclicGroup_cayley_spectrum`, `splitMetacyclicGroup_cayley_eigenspace` |
| Remark 3.4 (`rem34`, `lines 189–191`) | `rem34ConnSet`, `rem34_conj_pow_r_eq`, `rem34_conj_pow_r_notMem`, `rem34_rightCayley_spectrum_and_eigenspace`, `splitMetacyclic_five_four_rem34_witness` |
| Remark 3.5 (`rem35`, `lines 193–195`) | `zappaSzep_internal_tfae`, `matchedPair_eq_trivial_iff_normal_and_normal`, `zappaSzepUnionConnSet_cayley_iff_normal`, `perm_fin_four_zappaSzep_non_normal_cayley_witness`, `compositionSeries_non_normal_cayley_of_not_normal_term`, `perm_fin_four_compositionSeries_non_normal_cayley_witness` |

## Formalization Notes

None. See [Formalization Notes](#formalization-notes).

Source: Yang Chen and Xuanrui Hu, *Spectra and eigenspaces of non-normal Cayley graphs* (`main.tex`, `arXiv:2504.04134v1`).
