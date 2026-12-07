# Formalization of `arXiv:2505.03218`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

*A Characterization of Metaplectic Time-Frequency Representations* by Karlheinz Gröchenig and
Irina Shafkulovska (`meta_TF_covariance.tex`).

## Source & Attribution

- **Title**: *A Characterization of Metaplectic Time-Frequency Representations*
- **Author(s)**: Karlheinz Gröchenig, Irina Shafkulovska
- **Copyright**: Copyright © 2025 Karlheinz Gröchenig, Irina Shafkulovska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03218 (`arXiv:2505.03218v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every mathematical definition, lemma, proposition, theorem, corollary, and remark in
`meta_TF_covariance.tex` is formalized in Lean 4 (`v4.36.0`, `module` system) with zero
`sorry`s and zero custom axioms (standard Lean axioms: `[propext, Classical.choice, Quot.sound]`), generalized
from coordinate spaces $\mathbb{R}^d$ (`Fin d`) to Euclidean spaces `EuclideanSpace ℝ ι` over an
arbitrary finite index type `ι`.

## Architecture & Source Correspondence

### Layer 3 — `PaperLib.Analysis.Metaplectic` (`PaperLib/Analysis/Metaplectic`)

| Module | Contents |
|:--- |:--- |
| `PaperLib/Analysis/Metaplectic/TimeFrequencyShift.lean` | Phase-space coordinates on `EuclideanSpace ℝ (ι ⊕ ι)`, standard symplectic form, symmetric time-frequency shifts `tfShiftSchwartz` / `tfShiftLp` / `tfShiftTempered`, projective representation laws (`eq:rho_of_sum`, `eq:rho_of_sum_special`), strong and weak* orbit continuity, conjugation, and tensor factorization (`eq:rho_tensor`). |
| `PaperLib/Analysis/Metaplectic/SchwartzKernel.lean` | Sum-indexed Schwartz and $L^2$ tensor products (`sumTensor`, `lpTensor`), completed projective tensor isomorphism, multi-space tensor density, sequential-topological weak* equivalence, linear and bilinear tempered Schwartz kernel theorems, and translation/modulation-invariant tempered distributions. |
| `PaperLib/Analysis/Metaplectic/QuadraticChirp.lean` | Multidimensional symmetric quadratic chirp multipliers and upper/lower shear metaplectic generators on $\mathscr{S}$, $L^2$, and $\mathscr{S}'$. |
| `PaperLib/Analysis/Metaplectic/Operator.lean` | Generator intertwining and explicit five-shear construction of compatible metaplectic operators `metaplecticSchwartz`, `metaplecticLp`, and `metaplecticTempered` satisfying Stone–von Neumann intertwining (`eq:Stone_von-Neumann`). |
| `PaperLib/Analysis/Metaplectic/Irreducibility.lean` | Topological cyclicity of nonzero Schwartz vectors under symmetric time-frequency shifts, nonexistence of nonzero $L^p$ eigendistributions ($1 \le p < \infty$), the distributional Schur lemma, and projective uniqueness of unitary metaplectic intertwiners (`PaperLib/Analysis/Metaplectic.lean`). |

### Layer 4 — `Papers/arxiv-2505.03218/` (`Papers/arxiv-2505.03218.lean`)

| Source item (`meta_TF_covariance.tex`) | Lean module & main declaration(s) |
|:--- |:--- |
| Cross-Wigner distribution `(1.1)`, covariance `eq:n4`, general covariance `eq:n2`, and joint hypothesis witness | `MainTheorem.lean`: `Papers.arxiv_2505_03218.crossWigner`, `Papers.arxiv_2505_03218.crossWigner_apply`, `Papers.arxiv_2505_03218.crossWigner_diag_tfShiftSchwartz`, `Papers.arxiv_2505_03218.crossWigner_symmTFShiftSchwartz`, `Papers.arxiv_2505_03218.crossWignerBilinear_satisfies_main_theorem` |
| Theorem 1.1 (`thm:main`) | `MainTheorem.lean`: `Papers.arxiv_2505_03218.exists_metaplectic_of_isBilinearCovariant_of_measurable`, `Papers.arxiv_2505_03218.exists_metaplectic_of_seq_isBilinearCovariant_of_measurable`, `Papers.arxiv_2505_03218.existsUnique_metaplectic_of_isBilinearCovariant_of_nullMeasurable`, `Papers.arxiv_2505_03218.isBilinearCovariant_measurable_iff_exists_metaplectic` |
| Corollary 1.2 (`cor:from_main`) `(a)`–`(e)` | `MainTheorem.lean`: `Papers.arxiv_2505_03218.cor_from_main_phi_unique_and_linear`, `Papers.arxiv_2505_03218.cor_from_main_maps_into_schwartz`, `Papers.arxiv_2505_03218.cor_from_main_nondegenerate`, `Papers.arxiv_2505_03218.cor_from_main_lp2_isometry_extension`, `Papers.arxiv_2505_03218.cor_from_main_dense_range` |
| Remark 1.3 (sesquilinear version) | `MainTheorem.lean`: `Papers.arxiv_2505_03218.IsSesquilinearCovariant`, `Papers.arxiv_2505_03218.isSesquilinearCovariant_bilinearToSesquilinear_iff`, `Papers.arxiv_2505_03218.exists_metaplectic_of_isSesquilinearCovariant_of_measurable` |
| Lemma 3.1 (`cor:rep_kernel`) & Lemma 3.2 (`lem:Trep_extension`) | `OperatorCovariance.lean`: `Papers.arxiv_2505_03218.bilinear_schwartz_kernel_representation`, `Papers.arxiv_2505_03218.existsUnique_covariant_linearExtension` |
| Lemma 4.1 (`lem:injective`), Lemma 4.2 (`lem:Phi_of_Sum`), Lemma 4.3 (`lem:H_properties`), Lemma 4.4 (`lem:Phi_almost_uniq`) | `OperatorCovariance.lean`: `Papers.arxiv_2505_03218.injective_of_isOperatorCovariant`, `Papers.arxiv_2505_03218.tfShiftTempered_phi_add`, `Papers.arxiv_2505_03218.exists_int_symplecticForm_sub_eq`, `Papers.arxiv_2505_03218.projectiveKernel`, `Papers.arxiv_2505_03218.isClosed_projectiveKernel`, `Papers.arxiv_2505_03218.injective_quotient_comp_phi` |
| Proposition 4.5 (`prop:Phi_linear`) & Section 4 closing group-quotient remark | `ClosedSubgroupRigidity.lean` & `MainTheorem.lean`: `Papers.arxiv_2505_03218.eq_bot_of_continuous_injective_addMonoidHom_quotient`, `Papers.arxiv_2505_03218.eq_bot_and_exists_isUnit_matrix_of_measurable`, `Papers.arxiv_2505_03218.exists_isUnit_matrix_of_isOperatorCovariant_of_measurable` |
| Section 5 Proposition 5.1 ($L^p$ / weak*-density additivity) & Proposition 5.2 (`thm:main_uniqueV`) | `OperatorCovariance.lean`: `Papers.arxiv_2505_03218.additive_of_isOperatorCovariant_of_lp_or_dense_range`, `Papers.arxiv_2505_03218.exists_metaplectic_of_unique_isBilinearCovariant` |

## Expository Notes

All mathematical claims in the paper hold without formalization notes (`## Formalization Notes` is `None.`):
- In Equation `(1.3)` (`eq:vertauschung`) and `(3.6)` (`eq:vertausch_Trep_extend`), we retain the
  scalar parameter `c : ℂ` in full generality; whenever the projective kernel `H` is trivial (in
  particular under Theorem 1.1, Proposition 4.5, Proposition 5.1, or Proposition 5.2), `Φ 0 ∈ H`
  automatically forces `Φ 0 = 0` and `c = 1`.
- In Corollary 1.2(e) (line 331), `\lrd` is a LaTeX macro typo for `\lrdd = L^2(\mathbb{R}^{2d})`,
  since $\mathfrak{R}(f, g)$ is a function on phase space $\mathbb{R}^{2d}$; `cor_from_main_dense_range`
  proves norm density in $L^2(\mathbb{R}^{\iota \sqcup \iota}, \mathbb{C})$ alongside Fréchet
  density in $\mathscr{S}(\mathbb{R}^{\iota \sqcup \iota}, \mathbb{C})$ and weak* density in
  $\mathscr{S}'(\mathbb{R}^{\iota \sqcup \iota}, \mathbb{C})$.
