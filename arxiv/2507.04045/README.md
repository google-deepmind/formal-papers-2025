# Formalization of `arXiv:2507.04045v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adya Musson-Leymarie, *Computing in complete local equicharacteristic Noetherian rings via topological rewriting on commutative formal power series* (`arXiv:2507.04045v1`).

## Source & Attribution

- **Title**: *Computing in complete local equicharacteristic Noetherian rings via topological rewriting on commutative formal power series*
- **Author(s)**: Adya Musson-Leymarie
- **Copyright**: Copyright © 2025 Adya Musson-Leymarie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04045 (`arXiv:2507.04045v1`); DOI: https://doi.org/10.1007/s11786-025-00618-0; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all definitions, lemmas, propositions, theorems, and corollaries of Sections 1–3 of `arXiv:2507.04045v1` (`sn-article.tex`), together with non-vacuity witnesses for the main theorems. (Unproved open problems mentioned only in the prose Conclusion, such as the chains conjecture, are outside the formal theorems of the paper.)

## Module Overview

- [`PaperLib/RingTheory/LocalRing/CohenStructure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/LocalRing/CohenStructure.lean): Equicharacteristic local rings (`IsLocalRing.IsEquicharacteristic`), Zariski closedness of ideals in Noetherian local rings (`IsLocalRing.isClosed_ideal_of_isAdic`), and all five parts of the equicharacteristic Cohen structure theorem (`IsLocalRing.cohen_structure_equicharacteristic`, `IsRegularLocalRing.nonempty_mvPowerSeries_algEquiv_of_section`) on `Mathlib` and `TauCeti` carriers.
- [`TopologicalRewriting.lean`](Papers/arxiv_2507_04045/TopologicalRewriting.lean): Section 2 — abstract topological rewriting systems (`topRew`), characterizations in first-countable and metric spaces, normal forms (`Relation.IsNormalForm`), normalisation (`IsNormalising`), normal form properties (`HasNormalFormProp`, `HasUniqueNormalFormProp`, `HasUniqueNormalForms`), topological confluence (`IsFinitaryTopConfluent`, `IsInfinitaryTopConfluent`), and global attractivity of normal forms (`HasGloballyAttractiveNF`).
- [`PowerSeriesOrder.lean`](Papers/arxiv_2507_04045/PowerSeriesOrder.lean): Section 1.2 (analytic/order foundations) — degree-compatible admissible monomial orders (`MonomialOrder.IsDegreeCompatible`, `MonomialOrder.isDegreeCompatible_degLex`), support, leading monomials and coefficients, standard bases (`IsStandardBasis`), the $\delta$-ultrametric (`fpsDist`, `fpsMetricSpace`), completeness, equivalence with `WithPiTopology` and `maximalIdeal.adicTopology`, and leading-monomial degree valuation (`degree_leadingMonomial_eq_order`, `fpsDist_eq_pow_degree_leadingMonomial`).
- [`CompleteLocalRings.lean`](Papers/arxiv_2507_04045/CompleteLocalRings.lean): Section 1.1 & remaining Section 1.2 — the $I$-adic metric (`adicOrder`, `adicDist`, `adicMetricSpace`), metric completion and $\hat{I}$-adic topology, Zariski closedness (`isClosed_ideal_adicMetricSpace`, `isClosed_ideal_fpsMetricSpace`), `MvPowerSeries σ K` as completion of `MvPolynomial σ K` (`mvPolynomialCompletionRingEquiv`), non-finite-generation of `MvPowerSeries σ K` (`mvPowerSeries_not_finiteType`), Cohen structure theorem (`cohen_structure_theorem`), Artin–Tate lemma (`artin_tate_lemma`), and non-finite-generation of positive-dimensional complete local equicharacteristic Noetherian rings (`completeLocal_equichar_not_finiteType`).
- [`PowerSeriesRewriting.lean`](Papers/arxiv_2507_04045/PowerSeriesRewriting.lean): Subsections 3.1 & 3.2 — one-step formal power series reduction (`fpsStep`), topological rewriting (`fpsTopRew`) and its sequential characterization and transitivity (`fpsTopRew_trans`), Cauchy convergence of rewriting sequences (`cauchySeq_of_forall_fpsStep`, `tendsto_of_forall_fpsStep`), rewriting with chains (`fpsChainsRew`), normalisation (`isNormalising_fpsChainsRew`), global attractivity of normal forms (`hasGloballyAttractiveNF_fpsStep`), and standard representations (`HasStandardRep`, `hasStandardRep_of_fpsChainsRew_zero`).
- [`StandardBases.lean`](Papers/arxiv_2507_04045/StandardBases.lean): Subsection 3.3 — ideal congruence (`IdealCong`), Zariski soundness (`idealCong_of_fpsTopRew`), rewriting multiples to zero (`fpsChainsRew_mul_zero`), the translation lemma (`fpsChainsRew_translation`, `exists_fpsChainsRew_join_of_sub_fpsChainsRew_zero`), equality of ideal congruence and rewriting equivalences (`idealCong_eq_eqvGen_fpsTopRew_and_fpsChainsRew`), the nine-way characterization of standard bases (`standardBasis_tfae`), and an explicit non-vacuity witness (`witness_degLex_finTwo_rat_standardBasis`).

## Source Correspondence

| Source label (`sn-article.tex`) | Lean declaration(s) |
|:--- |:--- |
| `prop:adic-topology-metric` | `adicOrder`, `adicDist`, `adicMetricSpace`, `adicMetricSpace_toTopologicalSpace_eq_adicTopology` |
| `def:adic-completion` & topology proof | `adicCompletion_toTopologicalSpace_eq_adicTopology`, `isAdicComplete_adicCompletion_of_metric` |
| `def:complete-local-ring` | `completeSpace_adicMetricSpace_iff_isAdicComplete` |
| `def:equicharacteristic` & Remark | `IsLocalRing.IsEquicharacteristic`, `isEquicharacteristic_iff_exists_field_ringHom`, `isEquicharacteristic_iff_exists_isField_subring` |
| `prop:local-ring-is-zariski` | `IsLocalRing.isClosed_ideal_of_isAdic`, `isClosed_ideal_adicMetricSpace`, `isClosed_ideal_fpsMetricSpace` |
| `def:monomial-order` & $\delta$ metric | `MonomialOrder`, `MonomialOrder.IsDegreeCompatible`, `MonomialOrder.isDegreeCompatible_degLex`, `fpsMetricSpace`, `mvPolynomialCompletionRingEquiv` |
| `prop:Kxx-not-finitely-generated` | `mvPowerSeries_not_finiteType` |
| `thm:cohen-structure` | `IsLocalRing.cohen_structure_equicharacteristic`, `cohen_structure_theorem` |
| `def:leading`, `def:standard-basis` | `leadingMonomial`, `leadingCoeff`, `IsStandardBasis` |
| `prop:deg-lm-val` | `degree_leadingMonomial_eq_order`, `fpsDist_eq_pow_degree_leadingMonomial` |
| `lem:Artin-Tate` | `artin_tate_lemma` |
| `prop:comp-loc-equi-noeth-ring-not-finitely-generated` | `completeLocal_not_finiteType_of_section`, `completeLocal_equichar_not_finiteType` |
| `def:topological-rewriting-relation`, `prop:top-rew-charac` | `topRew`, `topRew_iff_forall_nhds`, `topRew_iff_mem_closure`, `topRew_iff_exists_seq_tendsto`, `topRew_iff_forall_dist_lt` |
| `def:normal-form`, `lem:charac-normal-forms` | `Relation.IsNormalForm`, `eq_of_isNormalForm_of_topRew`, `isNormalForm_of_forall_topRew_eq` |
| `def:normalising`, `def:nf-props`, `prop:equivalence-of-nf-properties` | `IsNormalising`, `HasNormalFormProp`, `HasUniqueNormalFormProp`, `HasUniqueNormalForms`, `hasUniqueNormalForms_of_hasUniqueNormalFormProp`, `hasUniqueNormalFormProp_of_hasNormalFormProp`, `hasNormalFormProp_of_hasUniqueNormalFormProp`, `hasUniqueNormalFormProp_of_hasUniqueNormalForms` |
| `def:top-conf`, `rmk:infty-implies-finitary` | `IsFinitaryTopConfluent`, `IsInfinitaryTopConfluent`, `IsInfinitaryTopConfluent.finitary` |
| `def:attractivity-nf`, `rmk:charac-attractivity-nf` | `HasGloballyAttractiveNF`, `hasGloballyAttractiveNF_iff_one_step` |
| `thm:fin-top-conf-implies-unique-nf`, `cor:fin-top-conf-implies-nf-prop` | `hasUniqueNormalForms_of_isFinitaryTopConfluent`, `hasUniqueNormalFormProp_of_isFinitaryTopConfluent`, `hasNormalFormProp_of_isFinitaryTopConfluent` |
| `lem:charac-top-rew-fps`, `prop:topRew-transitive` | `fpsStep`, `fpsTopRew`, `fpsTopRew_iff_exists_seq_tendsto`, `fpsTopRew_trans` |
| `lem:cauchy-rewriting-seq`, `rmk:cauchy-rewriting-sequences` | `cauchySeq_of_forall_fpsStep`, `tendsto_of_forall_fpsStep`, `cauchySeq_of_forall_reflGen_fpsStep`, `tendsto_of_forall_reflGen_fpsStep` |
| `prop:topChainsTransRew-normalising` | `fpsChainsRew`, `exists_isNormalForm_fpsChainsRew`, `isNormalising_fpsChainsRew` |
| `prop:Kxx-attractive-nf` | `hasGloballyAttractiveNF_fpsStep` |
| `def:standard-rep`, `rmk:standard-rep-reducible`, `prop:standard-rep-standard-basis` | `HasStandardRep`, `HasStandardRep.mem_ideal`, `HasStandardRep.not_isNormalForm`, `hasStandardRep_of_fpsChainsRew_zero` |
| `lem:f-rew-g-diff-in-ideal` | `IdealCong`, `idealCong_of_fpsTopRew` |
| `lem:rewrite-rule-to-zero` | `fpsChainsRew_mul_zero` |
| `lem:translation-lemma`, `cor:translation-lemma` | `fpsChainsRew_translation`, `exists_fpsChainsRew_join_of_sub_fpsChainsRew_zero` |
| `lem:cong-subrel-equivrew`, `thm:decide-ideal` | `eqvGen_fpsChainsRew_of_idealCong`, `idealCong_iff_eqvGen_fpsTopRew`, `idealCong_iff_eqvGen_fpsChainsRew`, `idealCong_eq_eqvGen_fpsTopRew_and_fpsChainsRew` |
| `thm:charac-standard-bases` | `standardBasis_tfae` |
