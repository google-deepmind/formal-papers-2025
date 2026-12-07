# Finite Groups with Many Normalizers (`arXiv:2503.22966`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Trivial-group conventions**: In Theorem 1.1, Theorem A, and Theorem B(a), the source paper follows the standard group-theoretic convention of considering nontrivial finite groups (for example, the trivial group vacuously satisfies subgroup-interval density since it has no strict subgroup inclusions). We formalize the exact nontrivial statements (`hasDenseNormalizers_iff_of_nontrivial`, `pgroup_unique_subgroup_tfae`, `isNilpotent_iff_of_hasPrimeOrderElements`) alongside unrestricted versions (`hasDenseNormalizers_iff_classification`, `isNilpotent_iff_of_hasPrimeOrderElements_unrestricted`).
- **Axiom usage**: All declarations except Theorem B(c) (`not_isSolvable_iff_mulEquiv_alternatingGroup_fin_five` in `Papers/arxiv_2503_22966/PrimeOrderNonSolvable.lean`) use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Theorem B(c) additionally relies on two `PaperLib` finite-simple-group classification megatheorems: `PaperLib.Group.isThompsonNGroupFamily_of_isNGroup` (Thompson's $N$-group classification) and `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff` (via `TauCeti.CFSGIndex.natCard_group_eq_expectedOrder`, CFSG carrier orders).

## Source & Attribution

- **Title**: *Finite groups with many normalizers*
- **Author(s)**: Marius Tărnăuceanu
- **Copyright**: Copyright © 2025 Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22966 (`arXiv:2503.22966v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers every compiled definition, theorem, lemma, corollary, and concrete example in `main.tex` (`arXiv:2503.22966v1`), placed inside `namespace Papers.arxiv_2503_22966` and stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Subgroup`, `Subgroup.normalizer`, `SemidirectProduct`, `Sylow`, `IsZGroup`, `QuaternionGroup`, `DihedralGroup`, `alternatingGroup`, `SplitMetacyclicGroup`, `TauCeti.IsFrobeniusComplement`, `PaperLib.NormalSubgroup.IsChiefSeries`).

## Section-to-Module Map

| Source Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2503_22966`) | Axioms |
|:--- |:--- |:--- |:--- |
| Sec. 1 defs, $\|N_G\| = \|L(G)\| \iff \|G\| = 1$, $\mathrm{ZM}(m, n, r)$, $Z(\mathrm{ZM}(m, n, r))$, Calhoun bijection | `Papers/arxiv_2503_22966/Basic.lean` | `HasDenseSubgroups`, `normalizerSet`, `HasDenseNormalizers`, `natCard_normalizerSet_eq_natCard_subgroup_iff`, `IsZMGroup`, `ZMGroup`, `ZMGroup.center_eq_zpowers`, `ZMGroup.calhounSubgroupEquiv`, `IsZMGroup.exists_mulEquiv_zmGroup` | Standard Lean axioms |
| Theorem 1.1 (dense normalizers) | `Papers/arxiv_2503_22966/DenseNormalizers.lean` | `hasDenseNormalizers_iff_of_nontrivial`, `hasDenseNormalizers_iff_classification` | Standard Lean axioms |
| Theorem A ($p$-groups with unique subgroup of order $p$) | `Papers/arxiv_2503_22966/PGroupUniqueSubgroup.lean` | `pgroup_unique_subgroup_tfae` and pairwise equivalences | Standard Lean axioms |
| Theorem B(a) & B(b) (Frobenius structure) | `Papers/arxiv_2503_22966/PrimeOrderGroups.lean` | `HasPrimeOrderElements`, `isNilpotent_iff_of_hasPrimeOrderElements`, `isSolvable_and_not_isNilpotent_iff_frobenius` | Standard Lean axioms |
| Theorem B(b) (chief series & factor order $p^b$) | `Papers/arxiv_2503_22966/PrimeOrderChiefSeries.lean` | `exists_chiefSeries_of_frobenius_primeOrder`, `orderOf_dvd_of_card_eq_prime_pow_mul`, `isSolvable_and_not_isNilpotent_iff_frobenius_chiefSeries` | Standard Lean axioms |
| Theorem B(c) (non-solvable prime-order groups $\cong A_5$) | `Papers/arxiv_2503_22966/PrimeOrderNonSolvable.lean` | `hasPrimeOrderElements_alternatingGroup_fin_five`, `not_isSolvable_iff_mulEquiv_alternatingGroup_fin_five` | Standard Lean axioms + 2 `PaperLib` CFSG/Thompson megatheorems |
| Sec. 2 non-normalizer bounds & cyclic Sylow subgroups | `Papers/arxiv_2503_22966/NonNormalizerCount.lean` | `nonNormalizerSet`, `natCard_subgroup_elemAbelian_sq`, `five_le_natCard_nonNormalizerSet_of_quaternionGroup_two_pow`, `isCyclic_or_isZMGroup_of_natCard_nonNormalizerSet_le_three`, `zmGroup_divisors_card_sub_two_le_nonNormalizerSet` | Standard Lean axioms |
| Lemma 2.1, Theorem 1.2(a)–(c), Sec. 2 remark & $D_{30}, D_{54}$ | `Papers/arxiv_2503_22966/FewNonNormalizers.lean` | `classification_of_natCard_nonNormalizerSet_le_three`, `natCard_normalizerSet_eq_sub_one_iff`, `natCard_normalizerSet_eq_sub_two_iff`, `natCard_normalizerSet_eq_sub_three_iff`, `zmGroup_divisors_card_add_le_six_of_natCard_normalizerSet_eq_sub_four`, `isZMGroup_and_natCard_normalizerSet_dihedralGroup_fifteen`, `isZMGroup_and_natCard_normalizerSet_dihedralGroup_twentySeven` | Standard Lean axioms |
| Theorem 1.2(d) & Corollary 1.3 | `Papers/arxiv_2503_22966/FourNonNormalizers.lean` | `natCard_subgroup_alternatingGroup_fin_four`, `natCard_normalizerSet_alternatingGroup_fin_four`, `natCard_normalizerSet_eq_sub_four_iff_of_not_isZMGroup`, `mulEquiv_alternatingGroup_fin_four_iff_of_not_isMulCommutative` | Standard Lean axioms |
