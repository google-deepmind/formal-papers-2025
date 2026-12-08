# Formalizing Colimits in Cat (`arXiv:2503.20704`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mario Carneiro and Emily Riehl's *"Formalizing colimits in $\mathcal{C}\mathrm{at}$"* (`arXiv:2503.20704`).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Formalizing colimits in Cat*
- **Author(s)**: Mario Carneiro, Emily Riehl
- **Copyright**: Copyright © 2025 Mario Carneiro and Emily Riehl (retained from `\Copyright{Mario Carneiro and Emily Riehl}` in `cat-has-colimits.tex`)
- **Source**: https://arxiv.org/abs/2503.20704 (`arXiv:2503.20704v2`); arXiv math.CT (2025, 2025-07-21; ITP 2025 proceedings source `cat-has-colimits.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all main theorems, propositions, lemmas, definitions, and concrete running examples from the compiled paper (`cat-has-colimits.tex`), including the homotopy category $\dashv$ nerve adjunction (`nerveAdjunction`), full faithfulness of the nerve functor (`nerveFunctor.fullyfaithful`), cocompleteness of `Cat.{u, u}` via reflectivity in `SSet.{u}` (`Cat.instHasColimits`), the $2$-coskeletality and strict Segal characterizations of nerves, the $2$-truncated nerve adjunction $\mathrm{ho}_2 \dashv \mathrm{nerve}_2$ and full faithfulness of $\mathrm{nerve}_2$, and all running examples on $\mathrm{B}\mathbb{N}$ and $S^1$.

## Module Organization

| Module | Paper Section(s) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2503_20704.NerveAndYoneda` | §1 (Yoneda & Nerve), §2.1 (`\ref{prop:2-coskeletal}`), §3.5 (`\ref{eq:cosk-kan-ext}`, `\ref{prop:strict-segal}`) | `nerveObjectsEquiv`, `nerveArrowsEquiv`, `nerveComposablePairsEquiv`, `yonedaAdjunctionOfLeftKanExtension`, `restrictedYonedaToCatIsoNerve`, `skTruncationAdjunction`, `truncationCoskAdjunction`, `nerveCosk₂Iso`, `nerve_isCoskeletal`, `isCoskeletal_two_iff_isRightKanExtension`, `isCoskeletal_two_iff_forall_isLimit`, `strictSegal_tfae`, `strictSegal_iff_exists_iso_nerve`, `isoNerveHoFunctorOfIsStrictSegal` |
| `Papers.arxiv_2503_20704.TruncatedNerveAdjunction` | §2.2 (`\ref{prop:quiv-adj}`, `\ref{prop:free-refl-quiv-adj}`, `\ref{ex:underlying-refl-quiv}`, `\ref{defn:homotopy-category}`, `\ref{prop:to-nerve2-mk}`, `\ref{prop:2-truncated-nerve-adj}`, `\ref{lem:nerve2-full}`) | `freeQuivAdjunction`, `freeRefl_universal_equiv`, `freeReflAdjunction`, `oneTruncation₂_id_edge`, `hoFunctor₂_universal_equiv`, `truncated₂_naturality_of_faces_degeneracies`, `toNerve₂Mk`, `toNerve₂_ext`, `nerve₂Adjunction`, `nerveFunctor₂_faithful`, `functorOfNerve₂Map`, `nerveFunctor₂Full`, `nerveFunctor₂FullyFaithful` |
| `Papers.arxiv_2503_20704.RunningExamples` | §1 (`\eqref{eq:first-example}`, $S^1$, $\mathrm{ho}(S^1) \cong \mathrm{B}\mathbb{N}$, coproduct–coequalizer presentations) | `catFin1`, `catFin2`, `catBBN`, `isColimitFirstExample`, `coequalizerInclZeroInclOneIsoBBN`, `s1Cofork`, `isColimitS1Cofork`, `s1Loop_mem_nonDegenerate`, `s1_nonDegenerate_eq_empty_of_two_le`, `not_isStrictSegal_s1`, `hoS1IsoAsSmallBBN`, `hoS1IsoBBN`, `sumCofan`, `isColimitSumCofan`, `isColimitCoprodPresentation`, `coequalizerCoprodPresentationIsoBBN`, `isColimitMacLanePresentation`, `coequalizerMacLanePresentationIsoBBN` |
| `Papers.arxiv_2503_20704.NerveAdjunctionAndColimits` | §1 & §2 (`\ref{thm:nerveAdj}`, `\ref{thm:nerveFF}`, `\ref{cor:cat-colimits}`, reflective colimit formula) | `nerveAdjunction`, `nerveFunctor_faithful`, `nerveFunctor_full`, `nerveFunctorFullyFaithful`, `nerveFunctorFullyFaithfulFromTruncated`, `reflectiveNerveFunctor`, `reflectiveColimitCocone`, `isColimitReflectiveColimitCocone`, `hasColimits_of_reflective_adjunction`, `cat_hasColimits`, `colimitCatIsoHoColimitNerve`, `colimitNerveFirstExampleIsoS1`, `hoColimitNerveFirstExampleIsoBBN`, `colimitFirstExampleViaNerveIsoBBN`, `intendedDomainSanityWitness` |

## Related formalizations

- **Companion Rocq/Coq formalization (Mario Carneiro, Emily Riehl)** ([https://github.com/UniMath/UniMath](https://github.com/UniMath/UniMath)) — Original Rocq/Coq formalization reported in arXiv:2503.20704 (referencing https://github.com/UniMath/UniMath); this Lean 4 package is an independent AI-generated formalization from the paper.
