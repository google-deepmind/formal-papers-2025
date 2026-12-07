# Simple Smooth Modules over the Lie Algebras of Polynomial Vector Fields (`arXiv:2506.18262`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Simple smooth modules over the Lie algebras of polynomial vector fields*
- **Author(s)**: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu, Rencai Lü, Kaiming Zhao, Yueqiang Zhao
- **Copyright**: Copyright © 2026 Zhiqiang Li, Cunguang Cheng, Shiyuan Liu, Rencai Lü, Kaiming Zhao, Yueqiang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18262 (`arXiv:2506.18262v1`); DOI: https://doi.org/10.1112/jlms.70543; Journal of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and example across Sections 2–7 of `arXiv:2506.18262` (`smooth-module-over-Witt-algebra-1-23.tex`) is formalized inside `namespace Papers.arxiv_2506_18262` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses.

### Canonical Carriers

- **Polynomial Witt Lie algebra $\mathfrak{g} = \mathcal{W}_n^+$**: `Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)` (`PaperLib/Algebra/Lie/WittAlgebra/Basic.lean`), equipped with monomial derivations `MvPolynomial.derivationMonomial`, $\mathbb{Z}$-grading `MvPolynomial.wittPiece`, filtration subalgebras `MvPolynomial.wittGe`, ideals `MvPolynomial.wittGeIdeal`, and Euler derivation `MvPolynomial.wittEuler`.
- **Formal Witt Lie algebra $\mathcal{L} = \mathcal{W}_n$**: `Derivation K (MvPowerSeries (Fin n) K) (MvPowerSeries (Fin n) K)` (`PaperLib/Algebra/Lie/WittAlgebra/Formal.lean`), with canonical filtration `MvPowerSeries.formalWittFiltration` and homogeneous Taylor components `MvPowerSeries.derivationHomogPart`.
- **Induced Lie modules $\mathrm{Ind}_{\mathfrak{b}}^{\mathfrak{g}} E$**: `LieModule.Induced` (`PaperLib/Algebra/Lie/InducedModule.lean`).
- **Weyl algebra $\mathcal{K}_n^+$, co-polynomial module $P_0$, and Shen–Larsson tensor modules $F(P, M) = P \otimes M$**: `WeylAlgebra`, `WeylAlgebra.CoPolyModule`, and `MvPolynomial.WittTensorModule` (`PaperLib/Algebra/Lie/WittAlgebra/TensorModule.lean`).
- **General linear representations $\mathfrak{gl}_n(K)$, exterior powers $\bigwedge^r(K^n) \cong V(\delta_r, r)$, and trace twists $M^\tau$**: `TauCeti.glIrreducible`, `exteriorPower.glLieModule`, `exteriorPower.fundamentalWeight`, and `TauCeti.GlTraceTwist`.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 | Definitions of smooth $\mathfrak{g}$- and $\mathfrak{g}_{\ge 0}$-modules and continuous $\mathcal{L}$-modules; Theorem 2.3 | `Papers/arxiv_2506_18262/Defs.lean`, `Papers/arxiv_2506_18262/FormalEquivalence.lean` | `IsSmoothWittModule`, `IsSmoothWittGeZeroModule`, `IsContinuousFormalWittModule`, `isSmoothWittModule_formalWittToPoly`, `isIrreducible_formalWittToPoly`, `isContinuousFormalWittModule_polyWittToFormal`, `isIrreducible_polyWittToFormal`, `existsUnique_continuousFormalWittModule_extending` |
| Section 3 | Weight & highest-weight modules; Proposition 3.3 ($V^{(r)}$ submodule); height $\ell_V$ & homogeneity; Proposition 3.4 ($\ell_V \ge 1$) | `Papers/arxiv_2506_18262/Defs.lean` | `IsWittWeightModule`, `IsWittHighestWeightVector`, `IsWittHighestWeightModule`, `wittAnnSubmodule`, `wittGeZeroAnnSubmodule`, `wittHeight`, `wittGeZeroHeight`, `IsHomogeneousSmoothModule`, `one_le_wittHeight_of_isIrreducible_not_isTrivial` |
| Section 4.1 | Induced filtration $F_{\le r}$, $\mathrm{Supp}$, $\mathrm{ht}$, $\mathrm{top}$, $\mathrm{lth}$; Lemmas 4.1–4.4; Corollary 4.5; Proposition 4.6 ($W \cap E \neq \{0\}$); Theorem 4.7 | `Papers/arxiv_2506_18262/InducedFiltration.lean`, `Papers/arxiv_2506_18262/InducedHeightGeTwo.lean` | `lie_mem_wittInducedFilt_of_mem_wittGe`, `lie_eq_zero_of_minimal_ht`, `sum_succ_lie_pderiv_eq_zero`, `lie_coord_eq_zero_of_minimal_ht_lth`, `lie_single_eq_zero_of_minimal`, `comap_induced_of_ne_bot`, `isIrreducible_induced_of_two_le_wittGeZeroHeight` |
| Section 4.2 | Theorem 4.8 ($\ell_V \ge 2$ classification); Lemma 4.9 ($n = 1, \ell_V = 1$) | `Papers/arxiv_2506_18262/InducedHeightGeTwo.lean` | `inducedWittAnnEquiv`, `isIrreducible_wittAnnSubmodule_and_induced_equiv`, `finrank_wittAnnSubmodule_eq_one_and_induced_equiv` |
| Section 5 | Simplicity of $P_0$; $\bigwedge^k(K^n) \cong V(\delta_k, k)$; $L_n(P_0, r)$ & $\tilde{L}_n(P_0, r)$; Lemma 5.2; Lemma 5.3; Lemma 5.4 ($\mathrm{Ind}_{\mathfrak{g}_{\ge 0}}^{\mathfrak{g}} M \cong F(P_0, M^\tau)$); Theorem 5.5 ($\ell_V = 1$); Theorem 5.6 (all simple smooth modules) | `Papers/arxiv_2506_18262/HeightOneKeyLemma.lean`, `HeightOneGrading.lean`, `HeightOneSingular.lean`, `HeightOneKoszul.lean`, `HeightOneLemma52.lean`, `HeightOneClassification.lean`, `MainClassification.lean` | `exteriorPowerEquivGlIrreducible`, `isIrreducible_wittTensorCoPoly_of_not_equiv_fundamental`, `wittTildeLnSubmodule_eq_maximalSubmodule`, `isIrreducible_quotient_wittTildeLnSubmodule`, `finrank_quotient_wittLnSubmodule_top`, `exists_ne_zero_tmul_mem_of_forall_finiteDimensional_eq_bot`, `inducedEquivWittTensorCoPoly`, `exists_equiv_of_isIrreducible_wittHeight_eq_one`, `lemma52_nontrivial_isIrreducible_smooth_wittHeight_eq_one`, `isIrreducible_wittHeight_eq_one_iff`, `simple_smooth_wittModule_classification` |
| Section 6 | Lemma 6.1; Lemma 6.2; Proposition 6.3; Theorem 6.4 (`(1) ⟺ (2) ⟺ (3)`) | `Papers/arxiv_2506_18262/LocallyFiniteBasic.lean`, `LocallyFiniteCharacterization.lean`, `MainClassification.lean` | `exists_common_eigenvector_tail_zero`, `exists_tail_monomial_eq_zero`, `exists_wittGe_lie_eq_zero_of_locallyFinite`, `isSmoothWittModule_iff_exists_locallyFinite`, `simple_wittModule_characterization_tfae` |
| Section 7.1 | $W(\varphi) = \mathrm{Ind}_{\mathfrak{g}_{\ge 0}}^{\mathfrak{g}} K v_\varphi$; Proposition 7.1 | `Papers/arxiv_2506_18262/HeightOneClassification.lean` | `wittCharInduced`, `isIrreducible_wittCharInduced_iff`, `wittCharInduced_unique_maximal_submodule_of_euler_eq_zero` |
| Section 7.2 | $\mathfrak{g}_1 = V(3) \oplus V(1)$ for $\mathcal{W}_2^+$; universal quasi-Whittaker modules $M(\phi)$; Lemma 7.2 ($\det A_\phi = 0$); Remark 7.3 ($\det A_\phi = -4$); Proposition 7.4 ($\mathrm{Ind}_{\mathfrak{g}_{\ge 0}}^{\mathfrak{g}} M(\phi)$) | `Papers/arxiv_2506_18262/QuasiWhittakerDecomp.lean`, `QuasiWhittakerCriterion.lean`, `MainClassification.lean` | `isCompl_witt2V3_witt2V1`, `isIrreducible_witt2V3`, `isIrreducible_witt2V1`, `QuasiWhittakerModule`, `quasiWhittakerModule_reducible_tfae`, `det_quasiWhittakerMatrix_exampleChar`, `isIrreducible_and_wittHeight_induced_quasiWhittakerModule` |
