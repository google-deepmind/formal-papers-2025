# Measure-Theoretic Aspects of Star-Free and Group Languages (`arXiv:2506.14134v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Ryoma Sin'ya and Takao Yuyama, *Measure-Theoretic Aspects of Star-Free and Group Languages* (`arXiv:2506.14134v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Measure-Theoretic Aspects of Star-Free and Group Languages*
- **Author(s)**: Ryoma Sin'ya, Takao Yuyama
- **Copyright**: Ryoma Sin'ya
- **Source**: https://arxiv.org/abs/2506.14134v1 (`arXiv:2506.14134v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live under `namespace Papers.arxiv_2506_14134` and are re-exported by `Papers/arxiv_2506_14134.lean`. The formalization builds directly on canonical `Mathlib` and `Cslib` carriers (`Language`, `Language.IsRegular`, `Language.SyntacticMonoid`, `Language.homSyntacticMonoid`, `FreeMonoid`, `Group.IsNilpotent`, `Group.nilpotencyClass`, `Group.IsSolvable`, `Subgroup.derivedSeries`, `DihedralGroup`, `SemidirectProduct`, `ZMod`, and `Filter.Tendsto`).

- **`Monoids.lean`**: Monoid recognition, division, left/right/two-sided quotients, syntactic monoid bridge (`recognizes_iff_syntacticMonoid_divides`), Green's relations (`GreenR`, `GreenL`, `GreenH`, `GreenJ`), idempotent powers, aperiodicity (`isAperiodic_iff_isHTrivial`), and finite monoid kernels (`kernel`, minimal left/right ideals, kernel `H`-class group structure).
- **`Defs.lean`**: Boolean closures (`boolClosure`, `mem_boolClosure_union_dnf`), local varieties (`IsLocalVariety`), language classes (`starFree`, `generalisedDefinite`, `groupLang`, `commGroupLang`, `gnilLe`, `gsolLe`), derived length (`derivedLength`), generalized definite normal form (`mem_generalisedDefinite_iff_normalForm`), Cesàro density (`lengthFreq`, `densityAvg`, `HasDensity`, `density`), and `C`-measurability (`innerDensity`, `outerDensity`, `IsCMeasurable`, `ext`, `rext`, `ConvergesFromInner`, `ConvergesFromOuter`).
- **`Density.lean`**: Example 1 (`ex:density`, rational density of regular languages via rational DFA transition-matrix rank-nullity and infinite monkey theorem), Lemma 1 (`lem:density`), Lemma 2 (`lem:groupdensity`), Lemma 3 (`lem:zero`), and Remark 1 (`rem:kernel`).
- **`Measurability.lean`**: Example 2 (`ex:dyck2`), `commGroupLang_isLocalVariety`, and Lemma 4 (`lem:closure`) with its two sharp qualifications and compiling counterexamples.
- **`StarFree.lean`**: Theorem 2 (`thm:sf`), Lemmas 5–7 (`lem:zeroone`, `lem:fiberinner`, `lem:kernelHtrivial`), Theorem 3 (`thm:algsf`), Theorem 4 (`thm:ind`), and Lemma 8 (`lem:ind`).
- **`ProfiniteDuality.lean`**: Free profinite monoid `ProfiniteWord` (as the compact Hausdorff closure of `FreeMonoid α` in the product of finite monoid quotients), Theorem 1 (`thm:duality`, Gehrke–Grigorieff–Pin 2008 Proposition 7.4), and Theorem 5 (`thm:group-robust`).
- **`GroupHierarchies.lean`**: Section 2.3 local varieties (`groupLang_isLocalVariety`, `gnilLe_isLocalVariety`, `gsolLe_isLocalVariety`, `n = 1` identities), all of Appendix A (Lemmas 9–13 and Theorem 6: `lem:two-gen-nilpotent`, `lem:two-gen-solvable`, `thm:embed-solvable`, `lem:solvable-length-n`, `lem:solvable-reduce`, `lem:WP-synt`), Proposition 1 (`prop:strict`), and Corollary 1 (`cor:strict-nilp-solv`).
- **`Counterexample.lean`**: Proposition 2 (`prop:counterexample`) via the 9-element transformation submonoid of `Function.End (Fin 4)` and intended-domain joint non-vacuity witnesses (`intended_domain_starFree_group_independence_witness`, `intended_domain_hierarchy_and_counterexample_witness`).

## Formalization Notes

During formalization of Lemma 4 (`lem:closure`, `main.tex:417-425`, `arXiv:2506.14134v1`), two slight qualifications of the literal statement were identified, witnessed by compiling counterexamples under standard Lean axioms, and proved in their exact sharp forms (which are sufficient for every downstream result in the paper):

1. **Extensivity of `Ext` (Lemma 4, `lem:closure`, `main.tex:417-425`, `arXiv:2506.14134v1`)**:
   The statement writes `C ⊆ Ext(C)` for an arbitrary class `C` of languages over `A`. Because every `C`-measurable language necessarily has a density (`Papers.arxiv_2506_14134.hasDensity_of_isCMeasurable`), extensivity fails if `C` contains a language whose Cesàro density does not exist. For any nonempty finite alphabet `α`, the explicit language `Papers.arxiv_2506_14134.noDensityLang` (words whose length lies in `[2^(2k), 2^(2k+1))` for some `k`) lacks a density (`Papers.arxiv_2506_14134.not_exists_hasDensity_noDensityLang`), and `Papers.arxiv_2506_14134.not_ext_extensive_unrestricted` shows `∃ C : Set (Language α), ¬ (C ⊆ ext C)` (witnessed by `{noDensityLang}`). Whenever every member of `C` has a density — in particular whenever `C ⊆ REG_A` — extensivity holds (`Papers.arxiv_2506_14134.ext_extensive_of_hasDensity`, `Papers.arxiv_2506_14134.ext_extensive_of_regular`), alongside unconditional monotonicity (`Papers.arxiv_2506_14134.ext_mono`) and idempotence (`Papers.arxiv_2506_14134.ext_idemp`).

2. **Regularity in local-variety closure (Lemma 4, `lem:closure`, `main.tex:417-425`, `arXiv:2506.14134v1`)**:
   The final sentence of Lemma 4 states that if `C` is a local variety then `Ext(C)` is also a local variety (where local varieties are defined in Section 2.2 to consist of regular languages). As Example 2 (`ex:dyck2`) already illustrates, for the local variety `commGroupLang Bool` (`Papers.arxiv_2506_14134.commGroupLang_isLocalVariety`), the non-regular equal-count language `Papers.arxiv_2506_14134.equalCountLang` belongs to `ext (commGroupLang Bool)` (`Papers.arxiv_2506_14134.equalCountLang_mem_ext_commGroupLang`, `Papers.arxiv_2506_14134.not_isRegular_equalCountLang`), yielding the counterexample `Papers.arxiv_2506_14134.not_ext_isLocalVariety_commGroupLang`. For every local variety `C`, `ext C` is closed under Boolean operations and left/right quotients (`Papers.arxiv_2506_14134.ext_closed_bool_quotient_of_isLocalVariety`), and its restriction to regular languages `rext C` is indeed a local variety (`Papers.arxiv_2506_14134.rext_isLocalVariety`).

## Theorem Correspondence

Every compiled definition, example, remark, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2506.14134v1`) is formalized as follows:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2506_14134.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (Density, L306–314) | `lengthFreq`, `densityAvg`, `HasDensity`, `density`, `IsNull`, `IsCoNull` | `Defs.lean` |
| Example 1 (`ex:density`, L316–322) | `exists_rat_density_of_isRegular`, `exists_density_of_isRegular`, `hasDensity_factor_one` | `Density.lean` |
| Lemma 1 (`lem:density`, L325–333) | `HasDensity.add_disjoint`, `HasDensity.sdiff`, `HasDensity.biSup_disjoint`, `HasDensity.mul_singleton_mul` | `Density.lean` |
| Lemma 2 (`lem:groupdensity`, L334–336) | `hasDensity_group_fiber`, `hasDensity_group_preimage` | `Density.lean` |
| Lemma 3 (`lem:zero`, L342–345) | `IsForbiddenWord`, `isNull_iff_exists_forbiddenWord` | `Density.lean` |
| Remark 1 (`rem:kernel`, L363–374) | `hasDensity_fiber_zero_of_notMem_kernel`, `hasDensity_kernel_preimage_one`, `exists_pos_density_fiber_of_mem_kernel` | `Density.lean` |
| Definition 2 (`C`-measurability, L378–398) | `innerDensity`, `outerDensity`, `IsCMeasurable`, `ext`, `rext`, `ConvergesFromInner`, `ConvergesFromOuter`, `isCMeasurable_iff_exists_inner_outer` | `Defs.lean` |
| Example 2 (`ex:dyck2`, L403–408) | `equalCountLang`, `equalCountLang_mem_ext_commGroupLang`, `not_isRegular_equalCountLang` | `Measurability.lean` |
| Lemma 4 (`lem:closure`, L417–425) | `ext_mono`, `ext_extensive_of_hasDensity`, `ext_extensive_of_regular`, `ext_idemp`, `ext_closed_bool_quotient_of_isLocalVariety`, `rext_isLocalVariety` (with counterexamples `not_ext_extensive_unrestricted`, `not_ext_isLocalVariety_commGroupLang`) | `Measurability.lean` |
| Theorem 1 (`thm:duality`, L443–446) | `ProfiniteWord`, `SatisfiesEquation`, `DefinedByEquations`, `isLocalVariety_iff_definedByEquations` | `ProfiniteDuality.lean` |
| Definition 3 / Sec. 2.3 (`Gnil`, `Gsol`, L459–465) | `derivedLength`, `gnilLe`, `gsolLe`, `groupLang_isLocalVariety`, `gnilLe_isLocalVariety`, `gsolLe_isLocalVariety`, `gnilLe_one_eq_commGroupLang`, `gsolLe_one_eq_commGroupLang` | `Defs.lean`, `GroupHierarchies.lean` |
| Proposition 1 (`prop:strict`, L480–483) | `gnilLe_ssubset_succ`, `gsolLe_ssubset_succ` | `GroupHierarchies.lean` |
| Theorem 2 (`thm:sf`, L487–489) | `ext_starFree_eq_ext_generalisedDefinite` | `StarFree.lean` |
| Lemma 5 (`lem:zeroone`, L493–495) | `mem_ext_generalisedDefinite_of_isNull`, `mem_ext_generalisedDefinite_of_isCoNull` | `StarFree.lean` |
| Lemma 6 (`lem:fiberinner`, L496–499) | `isCMeasurable_of_fiber_inner` | `StarFree.lean` |
| Lemma 7 (`lem:kernelHtrivial`, L507–511) | `mem_ext_gd_of_kernel_isHTrivial` | `StarFree.lean` |
| Theorem 3 (`thm:algsf`, L576–579) | `mem_ext_generalisedDefinite_iff_kernel_isHTrivial` | `StarFree.lean` |
| Theorem 4 (`thm:ind`, L616–622) | `hasDensity_inf_starFree_groupLang`, `exists_hasDensity_inf_starFree_groupLang` | `StarFree.lean` |
| Lemma 8 (`lem:ind`, L624–630) | `hasDensity_prefixSuffix_inf_groupLang` | `StarFree.lean` |
| Theorem 5 (`thm:group-robust`, L669–673) | `rext_inter_groupLang_eq`, `rext_inter_eq_of_ssubset_groupLang`, `not_subset_rext_of_ssubset_groupLang`, `rext_ssubset_of_ssubset_groupLang` | `ProfiniteDuality.lean` |
| Corollary 1 (`cor:strict-nilp-solv`, L725–732) | `rext_gnilLe_strict_hierarchy`, `rext_gsolLe_strict_hierarchy` | `GroupHierarchies.lean` |
| Proposition 2 (`prop:counterexample`, L753–764) | `counterexampleE`, `counterexampleF`, `counterexampleMonoid`, `counterexampleHom`, `counterexampleLang`, `ext_boolClosure_starFree_groupLang_eq`, `counterexampleLang_notMem_ext_boolClosure`, `rext_boolClosure_starFree_groupLang_ssubset_regular` | `Counterexample.lean` |
| Lemma 9 (`lem:two-gen-nilpotent`, L998–1000) | `exists_twoGen_finite_nilpotent_class` | `GroupHierarchies.lean` |
| Lemma 10 (`lem:two-gen-solvable`, L1006–1008) | `exists_twoGen_finite_solvable_derivedLength` | `GroupHierarchies.lean` |
| Theorem 6 (`thm:embed-solvable`, L1012–1015) | `exists_embed_twoGen_solvable` | `GroupHierarchies.lean` |
| Lemma 11 (`lem:solvable-length-n`, L1018–1020) | `exists_finite_solvable_derivedLength` | `GroupHierarchies.lean` |
| Lemma 12 (`lem:solvable-reduce`, L1023–1025) | `derivedLength_quotient_derivedSeries` | `GroupHierarchies.lean` |
| Lemma 13 (`lem:WP-synt`, L1046–1049) | `syntacticMonoid_wordProblem_mulEquiv` | `GroupHierarchies.lean` |
| Non-vacuity witnesses | `intended_domain_starFree_group_independence_witness`, `intended_domain_hierarchy_and_counterexample_witness` | `Counterexample.lean` |
