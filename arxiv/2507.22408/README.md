# On the generators of coordinate algebras of affine ind-varieties

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Chernov, *"On the generators of coordinate algebras of affine ind-varieties"* (`arXiv:2507.22408v3`, `main.tex`).

## Source & Attribution

- **Title**: *On the generators of coordinate algebras of affine ind-varieties*
- **Author(s)**: Alexander Chernov
- **Copyright**: Copyright © 2025 Alexander Chernov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22408 (`arXiv:2507.22408v3`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

Whereas the preprint assumes a base field $\mathbb{K}$ of characteristic zero, the formalization proves all Section 1–2 results over an arbitrary algebraically closed field `K` (`[Field K] [IsAlgClosed K]`) and all Section 3 local-basis results over an arbitrary field `K` (`[Field K]`), strictly generalizing the characteristic-zero hypothesis (while also instantiating a concrete characteristic-zero witness over $\overline{\mathbb{Q}}$).

## Formalization Notes

None.

## Module Structure

- [`Papers/arxiv_2507_22408.lean`](Papers/arxiv_2507_22408/): top-level umbrella module re-exporting all formalization files.
- [`Papers/arxiv_2507_22408/ProjectiveLimit.lean`](Papers/arxiv_2507_22408/ProjectiveLimit.lean): sequential projective systems of commutative `K`-algebras indexed by `ℕ`, inverse limits with the inverse-limit topology induced by discrete stages (`ProjLimit.instTopologicalSpace`, `ProjLimit.instIsTopologicalRing`, `ProjLimit.instContinuousConstSMul`), surjectivity of canonical projections under surjective transitions (`ProjLimit.proj_surjective`), Mittag-Leffler exactness of $\varprojlim$ along `ℕ` under surjective kernel transition maps (`ProjSystemHom.surjective_limit_of_ker_surjective`), non-Noetherianity and absence of countable generating sets for $\mathbb{K}^{\infty} = \prod_{i \in \mathbb{N}} \mathbb{K}$, and the isomorphism $\varprojlim_n \mathbb{K}^n \simeqₐ[\mathbb{K}] \mathbb{K}^{\infty}$.
- [`Papers/arxiv_2507_22408/AffineVariety.lean`](Papers/arxiv_2507_22408/AffineVariety.lean): affine algebraic varieties `AffineVariety K`, affine `n`-space `affineSpaceVar K n`, closed points and evaluation homomorphisms over algebraically closed fields (`evalClosedPoint`, `maxIdealOfClosedPoint`, `mapClosedPoint`, `mkClosedPoint`), existence of a closed point outside a proper closed subvariety (`exists_closedPoint_notMem_range_of_not_isIso`), and morphism extensionality (`AffineVarietyHom.ext_of_pullbackAlgHom`, `AffineVarietyHom.ext_of_closedPoints_eq`, `AffineVarietyHom.ext_of_apply_eq`).
- [`Papers/arxiv_2507_22408/Basic.lean`](Papers/arxiv_2507_22408/Basic.lean): affine ind-varieties `AffineIndVariety K` (Definition 1, including `Hom.id`, `Hom.comp`, `Iso`, `Iso.refl`, `Iso.symm`, `Iso.trans`, `Iso.bijective`, `exists_level_eq_ι`), coordinate algebras `AffineIndVariety.CoordinateRing` and affine ind-algebras `IsAffineIndAlgebra` (Definition 2) with continuous functoriality (`Hom.pullbackAlgHom`, `exists_hom_of_continuous_algHom`, `Iso.pullbackAlgEquiv`, `Iso.pullbackHomeomorph`, `exists_iso_of_continuous_algEquiv`), and strict affine ind-varieties `AffineIndVariety.IsStrict` (Definition 3) characterized by non-stabilization of the defining filtration (`isStrict_iff_not_eventually_iso`, `isStrict_iff_not_eventually_surjective`) alongside non-strictness of constant varieties (`not_isStrict_ofAffineVariety`).
- [`Papers/arxiv_2507_22408/Generators.lean`](Papers/arxiv_2507_22408/Generators.lean): Section 2 — Lemma 1 (`idealMap_maxIdealOfClosedPoint_eq_top` and `image_maxIdealOfClosedPoint_eq_univ`), multi-point evaluation and products of maximal ideals, Proposition 1 (`isStrict_iff_exists_surjective_kInfty`, `exists_continuous_surjective_kInfty_of_isStrict`, `isStrict_iff_exists_continuous_surjective_kInfty`, and `isStrict_iff_exists_surjective_ringHom_kInfty`), and Theorem 1.
- [`Papers/arxiv_2507_22408/LocalBasis.lean`](Papers/arxiv_2507_22408/LocalBasis.lean): Section 3 — Definition 4, Remark 1 (`exists_countable_isLocalBasis_iff_exists_dense_countable_span`, `exists_countable_isLocalBasis_iff_exists_dense_countable_rank`, `exists_dense_countable_rank_submodule`), canonical infinite affine space `affineSpaceInf K` ($\mathbb{A}^{\infty}$) and its strictness, Lemma 2 (Furter–Kraft, Lemma 1.5.2), cofinal subsequence equivalence (`restrictToSubseqAlgEquiv`, `restrictToSubseqHomeomorph`), Lemma 3, Proposition 2, Theorem 2 (`exists_dense_countable_rank_coordinateRing`), and intended-domain witnesses (`affineSpaceInf_witness`, `affineSpaceInf_dense_subspace_witness`, `affineSpaceInf_algebraicClosure_rat_witness`).

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2507_22408.*`) |
| :--- | :--- |
| Definition 1 (`lines 121–128`) | `AffineIndVariety`, `AffineIndVariety.Hom`, `AffineIndVariety.Hom.id`, `AffineIndVariety.Hom.comp`, `AffineIndVariety.Iso`, `AffineIndVariety.Iso.bijective`, `AffineIndVariety.exists_level_eq_ι` |
| Definition 2 (`lines 140–145`) | `AffineIndVariety.CoordinateRing`, `IsAffineIndAlgebra`, `AffineIndVariety.Hom.pullbackAlgHom`, `AffineIndVariety.exists_hom_of_continuous_algHom`, `AffineIndVariety.Iso.pullbackAlgEquiv`, `AffineIndVariety.Iso.pullbackHomeomorph`, `AffineIndVariety.exists_iso_of_continuous_algEquiv` |
| Definition 3 (`lines 149–151`) | `AffineIndVariety.IsStrict`, `AffineIndVariety.isStrict_iff_not_eventually_iso`, `AffineIndVariety.isStrict_iff_not_eventually_surjective`, `AffineIndVariety.not_isStrict_ofAffineVariety` |
| Lemma 1 (`lines 162–168`) | `idealMap_maxIdealOfClosedPoint_eq_top`, `image_maxIdealOfClosedPoint_eq_univ` |
| Proposition 1 (`lines 174–219`) | `isStrict_iff_exists_surjective_kInfty`, `exists_continuous_surjective_kInfty_of_isStrict`, `isStrict_iff_exists_continuous_surjective_kInfty`, `isStrict_iff_exists_surjective_ringHom_kInfty` |
| Theorem 1 (`lines 223–229`) | `not_isNoetherianRing_of_isStrict`, `not_countable_algebra_generators_of_isStrict`, `not_isNoetherianRing_and_not_countable_algebra_generators_of_isStrict` |
| Definition 4 (`lines 236–238`) | `AffineIndVariety.IsLocalBasis` |
| Remark 1 (`lines 240–242`) | `exists_countable_isLocalBasis_iff_exists_dense_countable_span`, `exists_countable_isLocalBasis_iff_exists_dense_countable_rank`, `exists_dense_countable_rank_submodule` |
| Lemma 2 (`lines 250–252`) | `exists_closedImmersion_affineSpace_comm` |
| Lemma 3 (`lines 256–284`) | `exists_continuous_surjective_from_affineSpaceInf`, `restrictToSubseqAlgEquiv`, `restrictToSubseqHomeomorph` |
| Proposition 2 (`lines 286–304`) | `exists_countable_isLocalBasis_affineSpaceInf`, `secAffineSpaceInf`, `proj_comp_secAffineSpaceInf` |
| Theorem 2 (`lines 246–248, 308–311`) | `exists_countable_isLocalBasis`, `exists_dense_countable_rank_coordinateRing`, `affineSpaceInf_witness`, `affineSpaceInf_dense_subspace_witness`, `affineSpaceInf_algebraicClosure_rat_witness` |
