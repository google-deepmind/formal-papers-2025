# Distributive Laws of Monadic Containers (`arXiv:2503.17191v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Chris Purdy and Stefania Damato, *"Distributive Laws of
Monadic Containers"* (`arXiv:2503.17191v2`), proving all definitions, examples, lemmas,
propositions, theorems, and appendix derivations from the compiled paper
(`mainmatter/monadic-cont.tex` through `proofs/list-cont-s3.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distributive Laws of Monadic Containers*
- **Author(s)**: Chris Purdy, Stefania Damato
- **Copyright**: Copyright © 2025 Christopher Purdy and Stefania Damato. Authors' Accepted Manuscript
- **Source**: https://arxiv.org/abs/2503.17191 (`arXiv:2503.17191v2`; arXiv `cs.LO`, `math.CT`, `math.LO`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two minor hypothesis and orientation discrepancies in `arXiv:2503.17191v2` are documented below
together with counterexamples and sharp formalizations in `Papers.arxiv_2503_17191`.

### 1. Singleton Unit-Position Hypotheses in the Categorical and Composite Bijections (`mainmatter/distr-laws.tex:20–22`, `mainmatter/composite-monad-cont.tex:22,41–47`)

- **Compiled statement**: In `mainmatter/distr-laws.tex:20–22` and
  `mainmatter/composite-monad-cont.tex:22,41–47`, a monadic container
  distributive law between arbitrary monadic containers $(S \triangleleft P, \iota^S, \sigma^S,
  \mathrm{pr}^S)$ and $(T \triangleleft Q, \iota^T, \sigma^T, \mathrm{pr}^T)$ is stated to be in
  bijection both with a Beck distributive law of their induced monads and
  with a compatible composite monadic container (`mainmatter/composite-monad-cont.tex:5–20`),
  without assuming that $P\,\iota^S$ or $Q\,\iota^T$ is a subsingleton. Moreover,
  `mainmatter/composite-monad-cont.tex:41–47` states explicit $(u, v)$ formulas intended to extract
  a monadic container distributive law from any compatible composite without singleton unit-position
  assumptions.
- **Discrepancy & counterexamples**: Because the left and right unit laws of a Beck distributive law
  apply $\eta^S$ to constant families in $T$ and $\eta^T$ to constant values in $S$, the natural
  transformation equations leave the unit-position conditions `unit_ιS_p₁` ($v_1\,q\,p \asymp p$
  when $s = \iota^S$) and `unit_ιT_p₂` ($v_2\,q\,p \asymp q$ when $f = \mathrm{const}\,\iota^T$)
  unconstrained whenever $P\,\iota^S$ or $Q\,\iota^T$ has at least two elements. Specifically, taking
  the writer monadic container on `(Bool, true, &&)` and `readerMonadicContainer Bool` yields:
  1. a Beck distributive law outside the image of `toCatDistributiveLaw` when `Q ι^T = Bool` is
     non-subsingleton, formalized in
     `Papers.arxiv_2503_17191.MonadicDistributiveLaw.toCatDistributiveLaw_not_surjective`
     ([`DistributiveLaws.lean`](Papers/arxiv_2503_17191/DistributiveLaws.lean));
  2. a `CompatibleComposite` outside the image of `CompatibleComposite.ofDistributiveLaw` when
     `P ι^S = Bool` is non-subsingleton, formalized in
     `Papers.arxiv_2503_17191.CompatibleComposite.ofDistributiveLaw_not_surjective`
     ([`CompositeApplications.lean`](Papers/arxiv_2503_17191/CompositeApplications.lean));
  3. direct failure of the unguarded $(u, v)$ formulas in `mainmatter/composite-monad-cont.tex:41–47`,
     since no `MonadicDistributiveLaw` can satisfy `v₂ false .unit = true` alongside `unit_ιT_p₂`,
     formalized in
     `Papers.arxiv_2503_17191.MonadicDistributiveLaw.ofCompatibleComposite_formula_counterexample`
     ([`CompositeApplications.lean`](Papers/arxiv_2503_17191/CompositeApplications.lean)).
- **Formalization**: [`MonadicDistributiveLaw.toCatDistributiveLaw`](Papers/arxiv_2503_17191/DistributiveLaws.lean),
  [`CompatibleComposite.ofDistributiveLaw`](Papers/arxiv_2503_17191/CompatibleCompositeConstruction.lean), and
  [`catDistrLawOfCompatibleComposite`](Papers/arxiv_2503_17191/CompositeApplications.lean) require no subsingleton
  hypotheses, while [`MonadicDistributiveLaw.ofCatDistributiveLaw`](Papers/arxiv_2503_17191/DistributiveLaws.lean),
  [`MonadicDistributiveLaw.equivCatDistributiveLaw`](Papers/arxiv_2503_17191/DistributiveLaws.lean),
  [`MonadicDistributiveLaw.ofCompatibleComposite`](Papers/arxiv_2503_17191/CompositeApplications.lean), and
  [`compatibleCompositeEquivDistributiveLaw`](Papers/arxiv_2503_17191/CompositeApplications.lean) state the sharp
  hypotheses `[Subsingleton (C_S.B M_S.ι)]` and `[Subsingleton (C_T.B M_T.ι)]` (which hold
  automatically for every `SigmaUniverse`, list, coproduct, writer, and unit container).

### 2. Distributive Law Orientation in Section 7 and Swapped Unit Shapes in `mainmatter/composite-monad-cont.tex:44` (`mainmatter/composite-monad-cont.tex:44`, `mainmatter/no-go-theorems.tex:42,55,65`)

- **Compiled statement**: In `mainmatter/distr-laws.tex:26`,
  `arXiv:2503.17191v2` follows Beck's convention (`mainmatter/distr-laws.tex:9`): data
  $u_1 : \prod_{s : S} (P\,s \to T) \to T$ (interpreting as
  $\llbracket S \triangleleft P \rrbracket \circ \llbracket T \triangleleft Q \rrbracket
  \Rightarrow \llbracket T \triangleleft Q \rrbracket \circ \llbracket S \triangleleft P \rrbracket$)
  is a monadic container distributive law of $T \triangleleft Q$ over $S \triangleleft P$.
  Consistent with this convention, Example 4.3
  (`mainmatter/distr-laws.tex:76`) constructs a distributive law of any $S \triangleleft P$ over
  $(\top + E) \triangleleft \mathrm{Tr}$, and Proposition 5.2
  (`mainmatter/composite-monad-cont.tex:25`) builds a compatible composite on
  $(S \triangleleft P) \circ (T \triangleleft Q)$ from a distributive law of $S \triangleleft P$
  over $T \triangleleft Q$. However:
  1. in `mainmatter/composite-monad-cont.tex:44`, the formula extracting $u$ from a compatible
     composite $(\sigma, \mathrm{pr})$ on $(S \triangleleft P) \circ (T \triangleleft Q)$ writes
     $(\iota^T, \lambda\_.\, s)$ and $(f(\pi_2\,p), \lambda\_.\,\iota^S)$ with the unit shapes
     $\iota^S$ and $\iota^T$ swapped relative to the shape type $\sum_{s:S} (P\,s \to T)$ of
     $(S \triangleleft P) \circ (T \triangleleft Q)$ (the well-typed arguments are
     $(\iota^S, \lambda\_.\,t)$ and $(f(\pi_2\,p), \lambda\_.\,\iota^T)$);
  2. in `mainmatter/no-go-theorems.tex:42,55,65` (Lemma 7.3, Theorem 7.4, and
     Example 7.5), the prose states "a monadic container distributive law of
     $S \triangleleft P$ over $T \triangleleft Q$" (and "no monadic container distributive law of
     the list monadic container over the coproduct monadic container") while the formula
     $u_1\,s\,(\dots) = t$ (`mainmatter/no-go-theorems.tex:44`, `proofs/no-go-proofs.tex`) has type
     $u_1 : \prod_{s:S} (P\,s \to T) \to T$, which under Beck's convention
     (`mainmatter/distr-laws.tex:26`) is a distributive law of $T \triangleleft Q$ over
     $S \triangleleft P$ (for the example, of the coproduct monadic container over the list monadic
     container).
- **Discrepancy & witnesses**: Under Beck's convention (`mainmatter/distr-laws.tex:26`), a
  distributive law of `listMonadicContainer` over `coprodMonadicContainer Bool` (and hence a
  compatible composite of `listMonadicContainer` over `coprodMonadicContainer Bool`) exists via
  `coprodDistrLaw listMonadicContainer Bool`, whereas no distributive law of
  `coprodMonadicContainer Bool` over `listMonadicContainer` (`MonadicDistributiveLaw
  listMonadicContainer (coprodMonadicContainer Bool)`) exists. Both facts are formalized in
  `Papers.arxiv_2503_17191.coprod_list_distrLaw_orientation` and
  `Papers.arxiv_2503_17191.compatibleComposite_direction_counterexample`
  ([`NoGoTheorems.lean`](Papers/arxiv_2503_17191/NoGoTheorems.lean)).
- **Formalization**: `MonadicDistributiveLaw M_S M_T` carries the exact data
  $u_1 : \prod_{s:S} (P\,s \to T) \to T$ of Definition 4.2 (a Beck distributive law of
  `M_T` over `M_S`), [`MonadicDistributiveLaw.ofCompatibleComposite`](Papers/arxiv_2503_17191/CompositeApplications.lean)
  uses the well-typed arguments $(\iota^S, \lambda\_.\,t)$ and $(f(\pi_2\,p), \lambda\_.\,\iota^T)$,
  and [`composite_s3`](Papers/arxiv_2503_17191/NoGoTheorems.lean), [`too_many_constants`](Papers/arxiv_2503_17191/NoGoTheorems.lean), and
  [`no_list_over_coprod_distrLaw`](Papers/arxiv_2503_17191/NoGoTheorems.lean) are stated on `MonadicDistributiveLaw M_S M_T`
  matching the exact equations of `mainmatter/no-go-theorems.tex:44` and `proofs/no-go-proofs.tex`.

## Mathematical Scope & Architecture

All declarations live in `namespace Papers.arxiv_2503_17191` across the nine standalone modules
under [`Papers/arxiv_2503_17191/`](Papers/arxiv_2503_17191/). The
formalization builds directly on `Mathlib` polynomial functors (`PFunctor`, `PFunctor.comp`),
categorical monads and comonads (`CategoryTheory.Monad`, `CategoryTheory.Comonad`,
`CategoryTheory.MonadHom`), `Monoid`, polynomial lenses and unit container (`PFunctor.Lens`,
`PFunctor.id` from `PaperLib.CategoryTheory.PolynomialFunctor.{FreeMonad,Dirichlet}`), and Beck
monad distributive laws (`CategoryTheory.Monad.DistributiveLaw` from
`PaperLib.CategoryTheory.Monad.DistributiveLaw`), verified completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2503_17191/Containers.lean`](Papers/arxiv_2503_17191/Containers.lean) (`mainmatter/monadic-cont.tex`): containers `PFunctor`, container morphisms `ContainerHom`
  (`PFunctor.Lens`), full faithfulness of functorial interpretation `ContainerHom.equivNatTrans`,
  standard containers (`unitContainer` = `PFunctor.id`, `maybeContainer`, `listContainer`,
  `tailContainerHom`, `stateContainer`, `constPUnitContainer`, `readerContainer`), container
  composition `PFunctor.comp`, monadic containers `MonadicContainer`, morphisms
  `MonadicContainerHom`, monad interpretation `MonadicContainer.toMonad`, and `(1, Σ)`-type
  universes `SigmaUniverse`.
- [`Papers/arxiv_2503_17191/Examples.lean`](Papers/arxiv_2503_17191/Examples.lean) (`mainmatter/monadic-cont.tex`): monadic
  container and `Σ`-universe structures for lists (`listMonadicContainer`, `listSigmaUniverse`, and
  its strict-prefix-sum maximum characterization `listMonadicContainer_pr_prefix_spec`), state
  (`stateMonadicContainer`), coproducts/exceptions (`coprodMonadicContainer`,
  `coprodSigmaUniverse`), writer (`writerMonadicContainer`, including the bijection
  `monadicContainerConstPUnitEquivMonoid` with `Monoid`), and reader (`readerMonadicContainer`).
- [`Papers/arxiv_2503_17191/DistributiveLaws.lean`](Papers/arxiv_2503_17191/DistributiveLaws.lean)
  (`mainmatter/distr-laws.tex`): monadic container distributive
  laws `MonadicDistributiveLaw`, equivalence `MonadicDistributiveLaw.equivCatDistributiveLaw` with
  `CategoryTheory.Monad.DistributiveLaw` (under `[Subsingleton (C_S.B M_S.ι)]` and
  `[Subsingleton (C_T.B M_T.ι)]`, with counterexample
  `MonadicDistributiveLaw.toCatDistributiveLaw_not_surjective`), coproduct and reader distributive
  laws (`coprodDistrLaw`, `readerDistrLaw`) and their uniqueness (`unique_coprodDistrLaw`,
  `unique_readerDistrLaw`), and the bijection `matchedPairEquivWriterDistrLaw` with matching pairs
  of monoid actions.
- [`Papers/arxiv_2503_17191/CompatibleComposites.lean`](Papers/arxiv_2503_17191/CompatibleComposites.lean),
  [`Papers/arxiv_2503_17191/CompatibleCompositeAssocPos.lean`](Papers/arxiv_2503_17191/CompatibleCompositeAssocPos.lean), and
  [`Papers/arxiv_2503_17191/CompatibleCompositeConstruction.lean`](Papers/arxiv_2503_17191/CompatibleCompositeConstruction.lean)
  (`mainmatter/composite-monad-cont.tex`, `proofs/mnd-comp-assoc.tex`): compatible composite monadic containers `CompatibleComposite`, canonical
  monadic container injections `inlHom` and `inrHom`, the direct construction
  `CompatibleComposite.ofDistributiveLaw` from a distributive law, and complete proofs of all
  left/right unit, injection, middle unitary, and shape/position associativity equations.
- [`Papers/arxiv_2503_17191/CompositeApplications.lean`](Papers/arxiv_2503_17191/CompositeApplications.lean)
  (`mainmatter/composite-monad-cont.tex`): inverse construction
  `MonadicDistributiveLaw.ofCompatibleComposite`, bijection
  `compatibleCompositeEquivDistributiveLaw` between compatible composites and distributive laws
  (under `[Subsingleton (C_S.B M_S.ι)]` and `[Subsingleton (C_T.B M_T.ι)]`, with counterexamples
  `CompatibleComposite.ofDistributiveLaw_not_surjective` and
  `MonadicDistributiveLaw.ofCompatibleComposite_formula_counterexample`), Zappa–Szép product monoid
  `zappaSzepMonoid`, reader compatible composite `readerCompatibleComposite`, and refinement-type
  `Σ`-universe augmentation `refinementSigmaUniverse`.
- [`Papers/arxiv_2503_17191/MixedDistributiveLaws.lean`](Papers/arxiv_2503_17191/MixedDistributiveLaws.lean)
  (`mainmatter/monadic-cont.tex:195`, `mainmatter/mixed-distr-laws.tex`):
  directed containers `DirectedContainer` and their comonad interpretation
  `DirectedContainer.toComonad`, monadic-directed distributive laws
  `MonadicDirectedDistributiveLaw`, directed-monadic distributive laws
  `DirectedMonadicDistributiveLaw`, uniqueness of the writer–reader
  mixed distributive law `unique_writerReaderMixedLaw`, functional monoid actions
  `FunctionalMonoidAction` and `functionalMonoidActionEquivMonadicDirectedDistrLaw`, and
  `matchedPairEquivDirectedMonadicDistrLaw`.
- [`Papers/arxiv_2503_17191/NoGoTheorems.lean`](Papers/arxiv_2503_17191/NoGoTheorems.lean)
  (`mainmatter/no-go-theorems.tex`, `proofs/no-go-proofs.tex`,
  `proofs/list-cont-s3.tex`): constant shapes
  `MonadicContainer.IsConstantShape` as left-zeros (`MonadicContainer.constantShape_sigma_eq`),
  the `(S3)` property `MonadicContainer.SatisfiesS3At` / `MonadicContainer.HasS3Property` (including
  both the shape and position equations, verified for `listMonadicContainer` and analyzed for
  `stateMonadicContainer` via `stateMonadicContainer_s3_shape`,
  `stateMonadicContainer_satisfiesS3At_iff_subsingleton`, `stateMonadicContainer_hasS3Property_iff`,
  and `stateMonadicContainer_not_hasS3Property_of_nontrivial`), the unconditional composite `(S3)`
  lemma (`composite_s3`), the unconditional "too many constants" no-go theorem
  (`too_many_constants`), non-existence of distributive laws in
  `MonadicDistributiveLaw listMonadicContainer (coprodMonadicContainer E)` for `|E| ≥ 2`
  (`no_list_over_coprod_distrLaw`), orientation witnesses (`coprod_list_distrLaw_orientation`,
  `compatibleComposite_direction_counterexample`), and non-vacuity witnesses
  (`composite_s3_coprod_list_witness`, `composite_s3_list_reader_witness`,
  `too_many_constants_list_maybe_witness`).

## Related formalizations

- **chrisjpurdy/distr-laws-of-monadic-containers (Cubical Agda formalization by Chris Purdy and Stefania Damato)** ([https://github.com/chrisjpurdy/distr-laws-of-monadic-containers](https://github.com/chrisjpurdy/distr-laws-of-monadic-containers)) — Authors' original Cubical Agda formalization accompanying arXiv:2503.17191 (CALCO 2025, LIPIcs 342); this Lean 4 package is an independent AI-generated formalization from the paper.
