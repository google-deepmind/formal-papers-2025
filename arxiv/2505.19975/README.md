# Formalizing a Classification Theorem for Low-Dimensional Solvable Lie Algebras in Lean (`arXiv:2505.19975v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Transposed Parameter Indexing of $L_\alpha = F_{\alpha,0}$ and $M_\alpha = F_{\alpha,1}$ in Theorem 1.1(iii), Section 3 (p. 4), and Table 1

- **Source Location (`arXiv:2505.19975v1`)**:
  - Section 1, Theorem 1.1(iii) (`arxiv.tex`, line 290): lists "$L_\alpha$ for some $\alpha \in \mathbb{K}^\times$, or $M_\delta$ for some $\delta \in \mathbb{K}^\times / (\mathbb{K}^\times)^2$" as pairwise non-isomorphic representatives.
  - Section 3 (`arxiv.tex`, line 460): defines $L_\alpha := F_{\alpha,0}$ and $M_\alpha := F_{\alpha,1}$ and states that "if $\alpha = \gamma^2 \alpha'$ for some $\gamma \in \mathbb{K}^\times$, then $M_\alpha \cong M_{\alpha'}$, thus the isomorphism class $M_{[\alpha]}$, $[\alpha] \in \mathbb{K}^\times / (\mathbb{K}^\times)^2$, is well-defined."
  - Section 3, Table 1 (`arxiv.tex`, lines 503–504): labels `Dim3.Family K α 0` as $L_\alpha$ ($\alpha \in \mathbb{K}^\times$) and `Dim3.Family K α 1` as $M_{[\alpha]}$ ($\alpha \in \mathbb{K}^\times$).
- **Note**:
  By the paper's own isomorphism criterion `Dim3.Family.iso_iff` in Section 4.2 (`arxiv.tex`, lines 625–627),
  $$\mathrm{Family}\;\mathbb{K}\;\alpha\;\beta \cong \mathrm{Family}\;\mathbb{K}\;\alpha'\;\beta' \iff \exists \gamma \in \mathbb{K}^\times,\; \alpha = \gamma^2 \alpha' \;\wedge\; \beta = \gamma \beta'.$$
  Specializing this criterion to the two subfamilies $L_\alpha = F_{\alpha,0}$ ($\beta = 0$) and $M_\alpha = F_{\alpha,1}$ ($\beta = 1$) shows that their parameter spaces in the prose of Theorem 1.1(iii), Section 3 (line 460), and Table 1 are transposed:
  1. When $\beta = \beta' = 0$ ($L_\alpha = F_{\alpha,0}$), the condition $0 = \gamma \cdot 0$ places no constraint on $\gamma \in \mathbb{K}^\times$, so $L_\alpha \cong L_{\alpha'} \iff \exists \gamma \in \mathbb{K}^\times,\; \alpha = \gamma^2 \alpha'$. Consequently, $L_\alpha$ is classified up to isomorphism by the square class $[\alpha] \in \mathbb{K}^\times / (\mathbb{K}^\times)^2$.
  2. When $\beta = \beta' = 1$ ($M_\alpha = F_{\alpha,1}$), the condition $1 = \gamma \cdot 1$ forces $\gamma = 1$ and therefore $\alpha = \alpha'$. Consequently, $M_\alpha \cong M_{\alpha'} \iff \alpha = \alpha'$, so $M_\alpha$ is parameterized directly by $\alpha \in \mathbb{K}^\times$ rather than by $\mathbb{K}^\times / (\mathbb{K}^\times)^2$.
- **Formalized Counterexample and Amended Statements**:
  - `Papers.arxiv_2505_19975.Dim3.Family.L_iso_iff` and `Papers.arxiv_2505_19975.Dim3.Family.M_iso_iff` (`Papers/arxiv-2505.19975/ModelInvariants3.lean`) prove the sharp isomorphism criteria for $L_\alpha = F_{\alpha,0}$ and $M_\alpha = F_{\alpha,1}$.
  - `Papers.arxiv_2505_19975.Dim3.Family.L_iso_and_M_not_iso_of_sq_ne_one`, the concrete rational witness `Papers.arxiv_2505_19975.Dim3.Family.rat_L_four_iso_one_and_M_four_not_iso_one`, and the explicit universal disproofs `Papers.arxiv_2505_19975.Dim3.Family.not_M_iso_of_sq_mul` (for `arxiv.tex:460`) and `Papers.arxiv_2505_19975.Dim3.Family.not_L_pairwise_not_iso` (for `arxiv.tex:290, 292`) (`Papers/arxiv-2505.19975/Classification3.lean`) demonstrate over $\mathbb{K} = \mathbb{Q}$ ($\alpha = 4, \alpha' = 1, \gamma = 2 \in \mathbb{Q}^\times$) that $L_4 \cong L_1$ whereas $M_4 \not\cong M_1$.
  - `Papers.arxiv_2505_19975.Dim3.LClass`, `Papers.arxiv_2505_19975.Dim3.LClass_iso_iff`, `Papers.arxiv_2505_19975.Dim3.M_units_iso_iff`, `Papers.arxiv_2505_19975.Dim3.classification_modSquares`, `Papers.arxiv_2505_19975.ThmMainPairwiseNotIso`, and `Papers.arxiv_2505_19975.thm_main` (`Papers/arxiv-2505.19975/Classification3.lean`) formalize the irredundant classification indexing $L_{[\alpha]}$ by $\delta \in \mathbb{K}^\times / (\mathbb{K}^\times)^2$ and $M_u$ by $u \in \mathbb{K}^\times$ with full pairwise non-isomorphism, alongside the paper's verbatim Lean statement `Papers.arxiv_2505_19975.Dim3.classification`.

### 2. Omission of the Solvability Hypothesis in the Concluding Sentence of Section 5.4

- **Source Location (`arXiv:2505.19975v1`)**:
  - Section 5.4 (`arxiv.tex`, line 795): states "the very well known fact that every 3-dimensional Lie algebra is almost abelian", whereas eight lines earlier (`arxiv.tex`, line 787) the paper states the intended result for *solvable* Lie algebras ("every solvable Lie algebra of dimension at most three over a field is almost abelian").
- **Note**:
  A simple Lie algebra over a field $\mathbb{K}$ has no proper nonzero ideals; hence any abelian ideal is either $\{0\}$ (which would force $\dim L = 1$, impossible since simple Lie algebras are non-abelian) or $L$ itself (again impossible). Consequently, no simple Lie algebra over a field is almost abelian. Over any field $\mathbb{K}$ with $\operatorname{char} \mathbb{K} \neq 2$ (for example $\mathbb{K} = \mathbb{Q}$), the 3-dimensional Lie algebra $\mathfrak{sl}_2(\mathbb{K})$ is simple and therefore not almost abelian.
- **Formalized Counterexample and Amended Statements**:
  - `Papers.arxiv_2505_19975.LieAlgebra.not_isAlmostAbelian_of_isSimple`, `Papers.arxiv_2505_19975.slFinTwo_isSimple`, `Papers.arxiv_2505_19975.slFinTwo_not_isAlmostAbelian`, `Papers.arxiv_2505_19975.rat_slFinTwo_finrank_three_and_not_isAlmostAbelian`, and the explicit universal disproof `Papers.arxiv_2505_19975.not_forall_finrank_three_isAlmostAbelian` (`Papers/arxiv-2505.19975/Classification3.lean`) refute the literal prose claim at `arxiv.tex:795` using $\mathfrak{sl}_2(\mathbb{Q})$.
  - `Papers.arxiv_2505_19975.Dim3.isAlmostAbelian` and `Papers.arxiv_2505_19975.isAlmostAbelian_of_solvable_of_finrank_le_three` (`Papers/arxiv-2505.19975/Classification3.lean`) formalize the intended statement under the solvability hypothesis.

## Source & Attribution

- **Title**: *Formalizing a classification theorem for low-dimensional solvable Lie algebras in Lean*
- **Author(s)**: Viviana del Barco, Gustavo Infanti, Exequiel Rivas, Paul Schwahn
- **Copyright**: Copyright © 2025 Viviana del Barco, Gustavo Infanti, Exequiel Rivas, Paul Schwahn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19975 (`arXiv:2505.19975v1`); arXiv cs.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, lemma, proposition, theorem, and corollary in `arXiv:2505.19975v1` is formalized inside `namespace Papers.arxiv_2505_19975` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` declarations. Two minor prose discrepancies in `arXiv:2505.19975v1` (the transposed parameter indexing of $L_\alpha$ and $M_\alpha$ in Theorem 1.1(iii) / Section 3 / Table 1, and the omission of "solvable" at `arxiv.tex:795`) are formally disproved and repaired; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & 3 (Table 1): Low-dimensional Lie algebra instances | `Papers/arxiv-2505.19975/Instances.lean` | `LieAlgebra.mkAbelian`, `Dim1.Abelian`, `Dim2.Abelian`, `Dim2.Affine`, `Dim3.Abelian`, `Dim3.Heisenberg`, `Dim3.Heisenberg.equivTauCeti`, `Dim3.AffinePlusAbelian`, `Dim3.Hyperbolic`, `Dim3.Family`, `Dim3.L`, `Dim3.M`, `equivOfBasis` |
| Section 4.1 & 4.2: Dimensions 1 and 2 classification and non-redundancy | `Papers/arxiv-2505.19975/Classification12.lean` | `Dim1.classification`, `Dim1.isSolvable`, `Dim2.abelian_or_basis`, `Dim2.classification`, `Dim2.not_iso`, `Dim2.isSolvable`, `isSolvable_of_finrank_le_two`, `Dim2.abelian_iff`, `Dim2.affine_iff` |
| Section 4.2: Dimension 3 model invariants and non-isomorphism | `Papers/arxiv-2505.19975/ModelInvariants3.lean` | `Dim3.heisenberg_not_iso_affinePlusAbelian`, `Dim3.Family.not_iso_hyperbolic`, `Dim3.Family.iso_iff`, `Dim3.Family.L_iso_iff`, `Dim3.Family.M_iso_iff`, `Dim3.Family.L_not_iso_M` |
| Section 4.1: Dimension 3 adapted basis characterizations | `Papers/arxiv-2505.19975/Classification3Basis.lean` | `Dim3.commutator_finrank_le_two`, `Dim3.case1_center_le`, `Dim3.case1_not_center_le`, `Dim3.case2` |
| Section 1 (Theorem 1.1), Section 2 (simple vs. solvable), & Section 4.1–4.2: Full 3-dimensional classification, characterizations, Theorem 1.1, and formalization notes disproofs | `Papers/arxiv-2505.19975/Classification3.lean` | `Dim3.classification`, `Dim3.abelian_iff`, `Dim3.heisenberg_iff`, `Dim3.heisenberg_iff_commutator`, `Dim3.affinePlusAbelian_iff`, `Dim3.affinePlusAbelian_iff_commutator`, `Dim3.hyperbolic_iff`, `Dim3.hyperbolic_iff_adCommutator`, `Dim3.family_iff`, `Units.squareSubgroup`, `ModSquares`, `Dim3.LClass`, `Dim3.LClass_iso_iff`, `Dim3.M_units_iso_iff`, `Dim3.Family.not_M_iso_of_sq_mul`, `Dim3.Family.not_L_pairwise_not_iso`, `Dim3.PairwiseNotIso`, `Dim3.classification_modSquares`, `ThmMainPairwiseNotIso`, `thm_main`, `Dim3.isAlmostAbelian`, `isAlmostAbelian_of_solvable_of_finrank_le_three`, `LieAlgebra.not_isSolvable_of_isSimple`, `isSimple_or_isSolvable_of_finrank_le_three`, `LieAlgebra.not_isAlmostAbelian_of_isSimple`, `slFinTwo_isSimple`, `not_forall_finrank_three_isAlmostAbelian` |
| Section 5.1 & 5.2: Linear algebra and Lie algebra lemmas | `Papers/arxiv-2505.19975/GeneralResults.lean` | `LinearIndependent.iff_in_submodule`, `Submodule.linearIndependent_from_ambient`, `LinearIndependent.extend_fin_succ_fun`, `mkFinCons_from_linIndep`, `LieIdeal.map_eq_image_of_surj`, `LieIdeal.map_eq_image_of_surj'`, `LieIdeal.map_eq_image_of_surj''`, `LieEquiv.ofIdeals`, `Abelian.DerivationOfLinearMap`, `LieAlgebra.commutator`, `LieAlgebra.commutator_eq_span`, `LieAlgebra.abelian_iff_dim_comm_zero`, `LieEquiv.commutator_equiv`, `LieEquiv.center_map`, `LieAlgebra.dim_commutator_eq_of_lieEquiv`, `LieAlgebra.linearIndependent_of_bracket_ne_zero`, `LieAlgebra.solvable_of_ideal_and_quot_solvable`, `LieAlgebra.solvable_of_commutator_solvable` |
| Section 5.3, 5.4, & 7: Semidirect products, general series, almost abelian Lie algebras, and solvable codimension-1 splitting | `Papers/arxiv-2505.19975/SemidirectAlmostAbelian.lean` | `LieSemidirectProduct`, `LieSemidirectProduct.leftSubalgebra`, `LieSemidirectProduct.rightIdeal`, `Prod.toLieSemidirectProduct`, `LieSemidirectProduct.equivSemiDirectSum`, `GeneralAffine`, `GeneralHyperbolic`, `Dim2.Affine.equivGeneralAffine`, `LieAlgebra.IsAlmostAbelian`, `LieSemidirectProduct.isAlmostAbelian`, `LieAlgebra.semidirectProduct_of_codim_one_ideal`, `LieAlgebra.solvable_semidirectProduct_of_finrank_pos` |

## Related formalizations

- **Companion Lean formalization (Viviana del Barco, Gustavo Infanti, Exequiel Rivas et al.)** ([https://github.com/LieLean/LowDimSolvClassification](https://github.com/LieLean/LowDimSolvClassification)) — Original Lean formalization referenced in arXiv:2505.19975; this Lean 4 package is an independent AI-generated formalization from the paper.
