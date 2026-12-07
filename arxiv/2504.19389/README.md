# Formalization of `arXiv:2504.19389v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Owen Lynch and Markus Lohmayer, *"Directories: A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory"* (`arXiv:2504.19389v2`, April 2025).

## Source & Attribution

- **Title**: *Directories: A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory*
- **Author(s)**: Owen Lynch, Markus Lohmayer
- **Copyright**: Copyright © 2025 Owen Lynch, Markus Lohmayer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19389 (`arXiv:2504.19389v2`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Coverage**: All mathematical definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 2–3 and Appendices A–C of `directories.tex` (`arXiv:2504.19389v2`) are formalized faithfully in `namespace Papers.arxiv_2504_19389` and re-exported from [`Papers/arxiv_2504_19389.lean`](Papers/arxiv_2504_19389/).

## Formalization Notes

This section records two local discrepancies identified in the compiled LaTeX source of Owen Lynch and Markus Lohmayer, *"Directories: A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory"* (`arXiv:2504.19389v2`, `directories.tex`), together with formal counterexamples and repairs verified under standard Lean axioms:

1. **Appendix C Definition 2324 & Proposition 2360 (`directories.tex:2324–2362`, `arXiv:2504.19389v2`)**:
   - **Source statement**: In Appendix C ("Factorization Systems"), the definition of a factorization system (`directories.tex:2324–2356`) requires only that `(L, R)` contain all isomorphisms, be closed under composition, and admit a factorization `f = r ∘ l` with `l ∈ L`, `r ∈ R` for every morphism `f` (`Papers.arxiv_2504_19389.NaiveFactorizationSystem`). The orthogonality / unique diagonal lifting property is omitted. The immediately following proposition (`directories.tex:2360–2362`) then states that factorizations are unique up to unique isomorphism.
   - **Formal counterexample**: On `Type 0`, taking `L = ⊤` and `R = ⊤` satisfies `NaiveFactorizationSystem ⊤ ⊤` while failing `MorphismProperty.HasUniqueLiftingProperty ⊤ ⊤` (and hence failing unique factorization up to unique isomorphism). Proved under standard Lean axioms in `Papers.arxiv_2504_19389.naiveFactorizationSystem_top_not_orthogonal` ([`BoffFactorization.lean`](Papers/arxiv_2504_19389/BoffFactorization.lean)).
   - **Repair & downstream proofs**: Adding the unique lifting property `MorphismProperty.HasUniqueLiftingProperty L R` recovers exact equivalence with Mathlib's orthogonal factorization system `MorphismProperty.IsOrthogonalFactorization L R` (`Papers.arxiv_2504_19389.isOrthogonalFactorization_iff_naiveFactorizationSystem`). Under this standard definition, uniqueness up to unique isomorphism and every downstream Appendix C result—including the functor-category orthogonal factorization (`Papers.arxiv_2504_19389.functorCategory_isOrthogonalFactorization`), factoring monad morphisms (`Papers.arxiv_2504_19389.factoredMonad`), the `(bo, ff)` orthogonal factorization on `Cat` (`Papers.arxiv_2504_19389.boffFactorizationData`, `Papers.arxiv_2504_19389.hasUniqueLiftingProperty_boff`, `Papers.arxiv_2504_19389.existsUnique_hom_boff_factorization`), and the strict 2-monad structure on `DtryCat` (`Papers.arxiv_2504_19389.dtryCatTwoMonad`, `Papers.arxiv_2504_19389.dtryCatIsoTwoMonad`, `Papers.arxiv_2504_19389.dtryCatOpTwoMonad`)—are proved in full.

2. **Section 3.3 Diagram Direction for `DtryCat((-)^{op})^{op}` (`directories.tex:1550–1559`, `arXiv:2504.19389v2`)**:
   - **Source statement**: In Section 3.3 (`directories.tex:1550–1559`), the TikZ diagram illustrating a morphism `(d, X) → (d', X')` in `DtryCat((-)^{op})^{op}` draws the index map forward as `f₀ : Dtry[d] → Dtry[d']` and the 2-cell backward as `f₁ : X' ∘ f₀ ⇒ X`. This diagram describes `DtryCat((-)^{op})`, not `DtryCat((-)^{op})^{op}`.
   - **Formal counterexample**: For `Sym := ULift.{0} Bool` and `C := Discrete (ULift.{0} Bool)`, taking the empty directory `X = op ⟨none⟩` and a singleton directory `Y = op ⟨some (FreeTree.pure (op (Discrete.mk (ULift.up true))))⟩` gives an empty hom-type `IsEmpty (X ⟶ Y)` in `DtryCatOp Sym C := (DtryCat Sym Cᵒᵖ)ᵒᵖ`, whereas the forward-index / backward-morphism diagram type has a canonical element. Hence the two hom-types are not equivalent (`Papers.arxiv_2504_19389.dtryCatOp_diagram_direction_disproof`, [`DtryCatAlgebras.lean`](Papers/arxiv_2504_19389/DtryCatAlgebras.lean)).
   - **Repair & downstream proofs**: Consistent with Section 3.2 (`directories.tex:1428`) and the cartesian 2-algebra correspondence in Section 3.3 (`directories.tex:1569`), a morphism `(d, X) → (d', X')` in `DtryCatOp Sym C` consists of a backward index map `f₀ : Dtry[d'] → Dtry[d]` and forward components `f₁(p') : X(f₀(p')) ⟶ X'(p')` (`Papers.arxiv_2504_19389.dtryCatOpHomEquiv`). Under this definition, the equivalence `Papers.arxiv_2504_19389.dtryCatOpEquivFinFamOp`, the strict 2-monad `Papers.arxiv_2504_19389.dtryCatOpTwoMonad`, and the strict 2-algebra construction for cartesian strict monoidal categories `Papers.arxiv_2504_19389.cartStrictMonoidalDtryCatOpTwoAlgebra` are proved in full.

## Module Map

| Module | Paper Sections / Appendices | Key Declarations |
| --- | --- | --- |
| `PolynomialFunctors.lean` | Section 2.1 | Representable and polynomial functors on `PFunctor`, Lemma 444, Examples 458/464/472, `Dtry0` |
| `HalfDistributive.lean` | Appendix A | Half-distributive laws (Defs 1925, 1940, 1965, 2024; Lemmas 1969, 2028, 2036; Theorem 1998) |
| `FreePolyMonad.lean` | Section 2.2 | Free monad on a polynomial endofunctor (Def 715, Ex 719, Prop 729 tree & shapely colimit) |
| `Directories.lean` | Sections 2.2–2.3, App. A | `Dtry1`, `NonEmptyRecord`, `Dtry` monad via half-distributive law (Thm 2125, Def 910, Prop 933) |
| `PrefixFreePaths.lean` | Section 2.4 | Prefix-free finite path sets (Def 1115, Props 1119 & 1128, `dtryMonadIsoPrefixFree`, lex order) |
| `DtryCartesian.lean` | Appendix B | Cartesianness of `maybeMonad`, `FreeTree`, and `dtryMonad` |
| `CartesianLift.lean` | Appendix B | Cartesian monads, internal categories, and span promonads (Defs 2184/2210/2228, Prop 2224, Thm 2232) |
| `CartesianMonadLift.lean` | Appendix B | Lifting cartesian monads to 2-monads on internal categories (Theorem 2172 `liftInternalCatTwoMonad`) |
| `CatToInternalCat.lean` | Appendix B | Strict 2-functor `Cat → InternalCategory (Type u)` |
| `CartesianCatLift.lean` | App. B, Section 3.3 | Corollary 2176 (`liftCartesianMonadToCat`) and `dtryCat0SpanTwoMonad` |
| `FamConstructions.lean` | Section 3.2 | `Fam`, `FinFam`, `FinFamOp`, `FinFamIso`, and strict-index `FinFamFunEq` / `FinFamEq` / `FinFamFunEqOp` (Defs 1378/1407/1422/1434, Ex 1382) |
| `FinFamMonads.lean` | Section 3.2, App. C | Strict monads `finFamFunEqMonad`, `finFamEqMonad`, `finFamFunEqOpMonad` (Def 1442) |
| `BoffFactorization.lean` | Section 3.3, App. C | Orthogonal factorization systems, Def 2324 / Prop 2360 disproof (`naiveFactorizationSystem_top_not_orthogonal`) & repair (`isOrthogonalFactorization_iff_naiveFactorizationSystem`), factored monads (`factoredMonad`), `(bo, ff)` factorization on `Cat` (Prop 1490, Props 2366/2399/2405, Lemma 2426) |
| `DtryCat.lean` | Section 3.3 | `PathFamily_C` (Def 1508), `DtryCat`, Prop 1542 (`dtryCatEquivFinFam`), `DtryCatOp`, `DtryCatIso`, cross-shape sharpness witness |
| `DtryCatTwoMonad.lean` | Appendix C | Strict 2-monad `dtryCatTwoMonad` (Theorem 2527) and strict monad morphism `dtryCatToFinFamFunEqMonadHom` |
| `DtryCatVariantsTwoMonad.lean` | Section 3.3, App. C | Strict 2-monads `dtryCatIsoTwoMonad`, `dtryCatOpTwoMonad`, monad morphisms into `finFamEqMonad` / `finFamFunEqOpMonad`, and non-vacuity |
| `TwoAlgebras.lean` | Section 3.4 | Strict 2-algebras, lax/oplax/pseudo/strict 2-algebra morphisms, 2-cells, `TwoAlgCat`, free 2-algebras (`freeTwoAlgebra`), `StrictMonoidalCategory`, `CatTwoMonad.op2` (Defs 1579/1664/1759, Ex 1646) |
| `StrictTensorFin.lean` | Section 3.4 | Iterated strict tensor product `strictTensorFin` and block-associativity lemmas |
| `SymmetricMonoidalAlgebras.lean` | Section 3.4 | Symmetric-group coherence `extractIso`, `permIso`, and `equivIso` on symmetric monoidal categories |
| `StrictMonoidalAlgebras.lean` | Section 3.4 | Cocartesian and cartesian strict monoidal algebras of `finFamFunEqMonad` / `finFamFunEqOpMonad` and `TwoAlgebra.ofMonadHom` |
| `DtryCatBlockCoherence.lean` | Section 3.4 | Block-decomposition heterogeneous-equality coherence of `equivIso` over sigma equivalences |
| `DtryCatAlgebras.lean` | Section 3.3–3.4 | Symmetric strict monoidal `finFamEqMonad`-algebra (`symStrictMonoidalFinFamEqAlgebra`), Example 1601 pullbacks (`symStrictMonoidalDtryCatIsoTwoAlgebra`, `cocartStrictMonoidalDtryCatTwoAlgebra`, `cartStrictMonoidalDtryCatOpTwoAlgebra`), Erratum 2 disproof (`dtryCatOp_diagram_direction_disproof`), and joint non-vacuity (`dtryCatAlgebras_nonvacuity`) |
