# A Frattini Theory for Evolution Algebras (`arXiv:2507.01935v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel Ladra and Andrés Pérez-Rodríguez,
*A Frattini theory for evolution algebras*, `arXiv:2507.01935v1` (`math.RA`, 2025).

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, corollaries, remarks, and
worked examples from Sections 2–5 of `frattini_evolution.tex`,
together with reusable paper-independent foundations for Frattini theory, dually atomistic
algebras, abelian/almost-abelian algebras, relative supersolvability, and abelian socles in
`PaperLib/Algebra/NonAssociative/`.

All paper declarations live inside `namespace Papers.arxiv_2507_01935` and are built on canonical
`Mathlib` and `PaperLib` carriers (`NonUnitalSubalgebra`, `NonAssocAlgebra.Ideal`,
`NonAssocAlgebra.IsNilpotent`, `NonAssocAlgebra.IsSolvable`, `NonAssocAlgebra.upperAnnihilatingSeries`,
`EvolutionAlgebra.IsNaturalBasis`, `EvolutionAlgebra.OfMatrix`, `EvolutionAlgebra.submoduleSupport`).

## Reusable `PaperLib` Foundations

- `PaperLib/Algebra/NonAssociative/Frattini.lean`:
  Frattini subalgebra `NonAssocAlgebra.frattiniSubalgebra`, Frattini ideal `NonAssocAlgebra.frattiniIdeal`,
  `NonAssocAlgebra.IsPhiFree`, `NonAssocAlgebra.IsDuallyAtomistic`, Towers's non-generator,
  nilpotent Frattini equality, subalgebra-inheritance, and abelian-splitting lemmas.
- `PaperLib/Algebra/NonAssociative/Supersolvable.lean`:
  `NonAssocAlgebra.IsAbelian`, `NonAssocAlgebra.IsAlmostAbelian`,
  `NonAssocAlgebra.IsRelativeSupersolvable`, equivalence with `NonAssocAlgebra.IsSupersolvable`
  from `PaperLib.Algebra.EvolutionAlgebra.SubalgebraLattice`, Barnes's codimension-one theorem
  for maximal subalgebras of supersolvable algebras, `NonAssocAlgebra.abelianSocle`, and
  `NonAssocAlgebra.oneDimAbelianSocle`.

## Paper Module Layout & Theorem Correspondence

| Paper Item (`frattini_evolution.tex`) | Lean Module | Declaration(s) (`Papers.arxiv_2507_01935.*`) |
|---|---|---|
| §2 Remark `rem:id` (L181), basic ideals, annihilator | `Prelims.lean` | `supportIdeal`, `IsBasicIdeal`, `annihilator_eq_span_mul_self_eq_zero`, `isBasicIdeal_supportIdeal` |
| §2 Semiprime, semisimple, supersolvable, right-nilp. ↔ nilp. | `Prelims.lean` | `IsSemiprime`, `IsSemisimple`, `isSupersolvable_of_finrank_squareSubmodule_le_one`, `isRightNilpotent_iff_isNilpotent_of_comm` |
| §2.2 Lemmas `lem:frat1` (L259) & `lem:frat2` (L262) | `Prelims.lean` | `lem_frat1`, `lem_frat2` |
| §2.1 Family `𝒯_K`, `ℰ_k(λ₁,…,λₙ)`, CGOT classification | `FamilyT.lean` | `tkMatrix`, `tk2Matrix`, `IsFamilyT`, `isFamilyT_ofMatrix_tkMatrix`, `cgot_prop2_5_classification` |
| §2.1 Prop. `prop:T_parameters` (L231), Rem. `rem:split` (L243), Prop. `prop:ab_ideals` (L248) | `FamilyTProps.lean` | `prop_T_parameters`, `rem_split`, `prop_ab_ideals` |
| §3 Example `ex:1` (L270), unique nilradical `Nil(ℰ)` (L274) | `NilradicalBasic.lean` | `IsMaximalNilpotentIdeal`, `HasUniqueMaximalNilpotentIdeal`, `nilradical`, `ex1_two_maximal_nilpotent_ideals`, `ex1_not_hasUniqueMaximalNilpotentIdeal` |
| §3 Lemma `lem:lem1` (L279), Thm. `th:nilrad_dim1` (L287), Cor. `lem:annvsnilrad` (L320) | `NilradicalFamilyT.lean` | `lem_lem1`, `tkNilradicalSubmodule_eq_span`, `th_nilrad_dim1_ofMatrix`, `th_nilrad_dim1`, `lem_annvsnilrad` |
| §3.1 Prop. L334, Def. `def:basic_nilrad` (L342), Rem. L345 | `BasicNilradical.lean` | `upperAnnihilatingIdeal`, `prop_upperAnnihilating_largest_basic_nilpotent`, `basicNilradical`, `basicNilradical_eq_annihilatorIdeal_of_isFamilyT` |
| §3.2 Support projection `π_U`, `𝒩^i(ℰ)` (L348–389), Prop. `prop:nilp_super` (L379) | `SupersolvableSeries.lean` | `supportProj`, `IsStepGenerator`, `stepIdeal`, `supersolvableStep`, `supersolvableSeries`, `prop_nilp_super` |
| §3.2 Eq. (3.1) counterexample & repair, Remarks L367 & L370 | `SupersolvableSeriesProps.lean` | `eq_def_n1_rhs_ne_lhs_counterexample`, `eq_def_n1_repaired`, `ex_remark367_not_direct_sum`, `ex_remark370_quotient_ann_ne` |
| §3.2 Prop. `prop:nilp_series` (L395), Prop. `prop:sumsnil` (L410), Thm. L427, Def. L439 (`SNil(ℰ)`), Cor. `cor:snil_max` (L475), Rem. L495 | `SupersolvableNilradical.lean` | `prop_nilp_series`, `prop_sumsnil`, `thm_snil_largest`, `supersolvableNilradical`, `snil_eq_nilradical_of_isFamilyT`, `cor_snil_max`, `snil_inf_abelianSocle_eq_oneDimAbelianSocle` |
| §3.2 Example `ex:ejemplo` (L445) & Example L485 | `ExamplesSec3.lean` | `exEjemplo_series_one`, `exEjemplo_snil`, `exNilNeSnil_props` |
| §4 Eq. (4.1) `eq:def_asoc1` (L493), Thm. `th:nilrad_abelian` (L500), Thm. `th:phi-free1` (i) (L542) | `FrattiniFamilyT.lean` | `eq_def_asoc1`, `SplitsOverIdeal`, `th_nilrad_abelian`, `th_nilrad_abelian_otherwise`, `th_phi_free1_basic` |
| §4 Thm. `th:phi-free1` (L539), Prop. `prop:snil_ab` (L567), Thm. `th:equiv_frat` (L615) | `FrattiniTheory.lean` | `th_phi_free1`, `prop_snil_ab`, `equiv_pi_tk2_prod_ann_of_split`, `th_equiv_frat` |
| §4 Example L534 (`SNil(ℰ)²` not ideal) & Example L579 | `ExamplesSec4.lean` | `exSnilSqNotIdeal_props`, `exConversePhiFree_props` |
| §5 Example L671 (3-dim dually atomistic), Def. L756, Prop. `prop:char_aa` (L760) | `AlmostAbelian.lean` | `exSec5_isDuallyAtomistic`, `exSec5_not_isAbelian`, `exSec5_not_isAlmostAbelian`, `exSec5_not_isSemisimple`, `IsAlmostBasicAbelian`, `prop_char_aa` |
| §5 Prop. `prop:dually` (L771), Lemmas `lem:max_sub` (L795) & `lem:special_case` (L801) | `DuallyAtomisticAux.lean` | `en1Matrix`, `en2Matrix`, `prop_dually`, `prop_dually_of_isDuallyAtomistic`, `lem_max_sub`, `lem_special_case`, `not_isDuallyAtomistic_tk2Zero_of_three_le`, `not_isDuallyAtomistic_tk2_prod` |
| §5 Rem. L738, Prop. `prop:dually_tk` (L819), Thm. `th:aa_dually` (L744), counterexample & witnesses | `DuallyAtomistic.lean` | `rem_dually_atomistic_nec`, `prop_dually_tk_th_aa_dually_abelian_counterexample`, `prop_dually_tk`, `prop_dually_tk_full`, `th_aa_dually`, `th_aa_dually_full`, `nonvacuity_tk2_rat`, `nonvacuity_en1_rat` |

## Formalization Notes

Three minor literal statements in `frattini_evolution.tex`
(`arXiv:2507.01935v1`) require a sharpening hypothesis or restriction to hold literally as written;
for each, we commit a concrete counterexample on canonical carriers alongside the sharp repaired
statement and complete proofs of all downstream results:

1. **Second equality in Eq. (3.1) (`eq:def_n1`, `frattini_evolution.tex:352`, `arXiv:2507.01935v1`)**:
   The paper defines $\mathcal{N}^1(\mathcal{E})$ as
   $\sum_{j\in\overline{\Gamma_1}}\mathrm{Nil}(\mathcal{E}_{1,j}) + \sum_{j\in\Gamma_1} I_{1,j}$,
   where each $\mathcal{E}_{1,j} = \mathrm{span}\{e_k : k \in \mathrm{supp}(w_{1,j})\}$ is the
   minimal basic ideal in $\mathcal{T}_{\mathbb{K}}$ generated by the support of a one-dimensional
   abelian ideal $\mathrm{span}\{w_{1,j}\}$, and writes this as equal to
   $\sum_{I\subset\mathcal{E}\text{ basic ideal},\,I\in\mathcal{T}_{\mathbb{K}}}\mathrm{Nil}(I) + \mathrm{ann}(\mathcal{E})$.
   On $\mathcal{E} = \mathcal{E}_2(1,-1,1)$ ($e_1^2 = -e_2^2 = e_3^2 = e_1+e_2$), the defining
   left-hand side is $\mathrm{span}\{e_1+e_2\}$ (dimension $1$), whereas $\mathcal{E}$ itself is a
   basic ideal in $\mathcal{T}_{\mathbb{K}}$ whose nilradical is $\mathrm{span}\{e_1+e_2, e_3\}$
   (dimension $2$), so the right-hand side is strictly larger
   (`Papers.arxiv_2507_01935.eq_def_n1_rhs_ne_lhs_counterexample`).
   Restricting the sum on the right-hand side to basic ideals $I \in \mathcal{T}_{\mathbb{K}}$
   satisfying $\mathrm{supp}(I) = \mathrm{supp}(I^2)$ yields the exact equality
   (`Papers.arxiv_2507_01935.eq_def_n1_repaired`), and using the paper's defining left-hand side
   keeps all subsequent steps of the series $\mathcal{N}^i(\mathcal{E})$ and $\mathrm{SNil}(\mathcal{E})$
   intact (on $\mathcal{E}_2(1,-1,1)$, the element $e_3$ enters at step $\mathcal{N}^2(\mathcal{E})$).

2. **Omitted non-abelian hypothesis in Proposition `prop:dually_tk` (`frattini_evolution.tex:819-821`) and Theorem `th:aa_dually` (`frattini_evolution.tex:744-750`, `arXiv:2507.01935v1`)**:
   Although Section 5 notes earlier (`frattini_evolution.tex:737`) that every abelian evolution
   algebra is dually atomistic, the formal statements of Proposition `prop:dually_tk` and
   Theorem `th:aa_dually` omit the condition that $\mathcal{E}$ is non-abelian. For any abelian
   evolution algebra such as the two-dimensional zero-product algebra
   `OfMatrix (0 : Matrix (Fin 2) (Fin 2) K)`, we have $\mathrm{SNil}(\mathcal{E}) = \mathcal{E}$
   (hence $\mathrm{supp}(\mathrm{SNil}(\mathcal{E})) = \mathrm{supp}(\mathcal{E})$) and
   $\mathcal{E}$ is dually atomistic, yet $\mathcal{E}$ is not isomorphic to $\mathcal{E}_2(1,-1)$
   or to any $\mathcal{E}_{n,1}$
   (`Papers.arxiv_2507_01935.prop_dually_tk_th_aa_dually_abelian_counterexample`).
   Adding $\neg\mathrm{IsAbelian}$ (or including the abelian case explicitly in the classification
   disjunction, and taking $n \ge 1$ for $\mathcal{E}_{n,1}$ so it is non-abelian) gives the sharp
   repaired characterizations `Papers.arxiv_2507_01935.prop_dually_tk`,
   `Papers.arxiv_2507_01935.prop_dually_tk_full`, `Papers.arxiv_2507_01935.th_aa_dually`, and
   `Papers.arxiv_2507_01935.th_aa_dually_full`.

3. **Minor proof-case completion in Theorem `th:nilrad_abelian` (`frattini_evolution.tex:526`, `arXiv:2507.01935v1`)**:
   In the proof of `(v) => (i)`, the text considers $\mathrm{codim}(\mathrm{ann}(\mathcal{E})) > 2$
   only via $k \ge 3$ in $\mathcal{E}_k(\lambda_1,\dots,\lambda_n)$, omitting the case $k = 2$ with
   some $\lambda_j \neq 0$ for $j > 2$ (e.g., $\mathcal{E}_2(1,-1,1)$). The theorem statement itself
   holds verbatim: when $k = 2$ and $\lambda_j \neq 0$ ($j > 2$), we have $e_j \in \mathrm{Nil}(\mathcal{E})$
   with $e_j^2 = \lambda_j(e_1+e_2) \neq 0$, so $\mathrm{Nil}(\mathcal{E})$ is still non-abelian and
   $\mathrm{Nil}(\mathcal{E})^2 = \mathcal{E}^2$ (`Papers.arxiv_2507_01935.th_nilrad_abelian`,
   `Papers.arxiv_2507_01935.th_nilrad_abelian_otherwise`).

## Source & Attribution

- **Title**: *A Frattini theory for evolution algebras*
- **Author(s)**: Manuel Ladra, Andrés Pérez-Rodríguez
- **Copyright**: Copyright © 2025 Manuel Ladra, Andrés Pérez-Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01935 (`arXiv:2507.01935v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
