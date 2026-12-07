# Calculating monad transformers with category theory (`arXiv:2503.20024v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Oleksandr Manzyuk, *"Calculating monad transformers with category theory"* (`arXiv:2503.20024v1`), built over `Mathlib` and `PaperLib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Calculating monad transformers with category theory*
- **Author(s)**: Oleksandr Manzyuk
- **Copyright**: Copyright © 2025 Oleksandr Manzyuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20024 (`arXiv:2503.20024v1`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, propositions, diagrammatic proofs, Haskell `join`/`bind` derivations, concrete transformer identifications (`StateT`, `WriterT`, `ReaderT`, `ExceptT`), and remarks across Sections 2–6 of `calc-mts-with-cat-th.tex` (`arXiv:2503.20024v1`), isolated inside `namespace Papers.arxiv_2503_20024`.

## Module Map

| Module | Paper Section | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2503_20024.AdjunctionTranslation` | Section 2 | Hom-set / unit–counit adjunction equivalence, `translateMonad`, diagrammatic proofs of unit & associativity laws, functoriality & composition, `monadBind`, and unique `typeRightStrength` |
| `Papers.arxiv_2503_20024.StateTransformer` | Section 3 | General closed `cccStateMonad` / `cccStateTransformer`, `typeStateAdj` (`- × S ⊣ (-)^S`), `stateTMonad`, Haskell `join` calculation, `MonadIso` to `ofTypeMonad (StateT S m)`, witness on `StateT ℕ Option` |
| `Papers.arxiv_2503_20024.WriterTransformer` | Section 4 | Right `M`-sets `Action (Type u) Mᵐᵒᵖ`, free–forgetful adjunction, diagrammatic strong-monad lifting, `writerTMonad`, Haskell `join` derivation, `writerTMonadOpIso` / `writerTMonadIso` to `ofTypeMonad (WriterT M m)`, `FreeMonoid Bool` order witness, Remarks 4.1–4.3 (`tensoringRight`, `rightMSetEquivAlgebra`, `writerDistributiveLaw`) |
| `Papers.arxiv_2503_20024.ReaderTransformer` | Section 5 | Parametrized category `EnvCat C E`, adjunction `envAdj` for `[Closed E]`, diagrammatic strong-monad lifting, `readerTMonad`, Haskell `join` derivation, `readerTMonadIso` to `ofTypeMonad (ReaderT E m)`, Remarks 5.1–5.2 (`internalHom` monoidal functor on `cartesianComon`, `envCatIsoKleisli`) |
| `Papers.arxiv_2503_20024.ErrorTransformer` | Section 6 | Coslice category `Under E`, `Under.costarAdjForget E` (`≅ coprodMonad E`), strength-free lifting `liftMonadToUnder`, `cccErrorTMonad` / `errorTMonad`, Haskell `join` derivation, `errorTMonadIso` to `ofTypeMonad (ExceptT E m)`, witness on `ExceptT String Option` |

## Upstream Carriers Reused

- `CategoryTheory.Adjunction`, `CategoryTheory.Monad`, `CategoryTheory.Monad.Algebra`, `CategoryTheory.Kleisli`, `CategoryTheory.ofTypeMonad`, `CategoryTheory.Monad.ofMon` (`Mathlib.CategoryTheory.*`)
- `CategoryTheory.Action`, `CategoryTheory.Under`, `CategoryTheory.coprodMonad`, `CategoryTheory.MonoidalClosed`, `CategoryTheory.cartesianComon`, `CategoryTheory.tensoringRight` (`Mathlib.CategoryTheory.*`)
- `StateT`, `ReaderT`, `ExceptT`, `WriterT` (`Mathlib.Control.Monad.*`)
- `CategoryTheory.Monad.RightStrength`, `CategoryTheory.Monad.DistributiveLaw`, `CategoryTheory.Monad.StrictLifting`, `CategoryTheory.Monad.exceptTypeMonad` (`PaperLib.CategoryTheory.Monad.*`)

## Build

```bash
lake build
```

## Formalization Notes

Comparison against compiled `calc-mts-with-cat-th.tex` (`arXiv:2503.20024v1`, Oleksandr Manzyuk) revealed the following typographical slips and convention notes in the source text:

1. **Right triangle identity notation (Section 2, Eq. (2.4), `calc-mts-with-cat-th.tex:148`)**:
   - *Source text*: Writes the second morphism of the right triangle identity as `ε_{U(ε_Y)} : UFUY → UY`.
   - *Clarification*: Since `ε` is indexed by objects of `𝒟` whereas `U(ε_Y) : UFUY → UY` is a morphism in `𝒞`, the intended morphism is `U(ε_Y) : UFUY → UY`.
   - *Formalization*: `Papers.arxiv_2503_20024.adjunction_counit_unit_triangles` proves `adj.unit.app (U.obj Y) ≫ U.map (adj.counit.app Y) = 𝟙 (U.obj Y)`.

2. **Codomain typo for action map (Section 4, `calc-mts-with-cat-th.tex:363`)**:
   - *Source text*: Prints *"A map `a : X × M → M` is an action..."*.
   - *Clarification*: The codomain of a right `M`-action on `X` is `X`, i.e., `a : X × M → X` (matching `calc-mts-with-cat-th.tex:331, 367`).
   - *Formalization*: `Papers.arxiv_2503_20024.IsRightActionDiagram` and `Papers.arxiv_2503_20024.rightActionMap` type the action morphism as `A.V ⊗ M ⟶ A.V`.

3. **Omitted subscript in strength component (Section 4, `calc-mts-with-cat-th.tex:542–543`)**:
   - *Source text*: Writes `b = T(a) ∘ t_{X×M} : T(X×M)×M → T(X×M)`.
   - *Clarification*: The second subscript `, M` is omitted; the strength component at `(X × M, M)` is `t_{X×M, M} : T(X×M)×M → T((X×M)×M)`.
   - *Formalization*: `Papers.arxiv_2503_20024.liftedActionMor` evaluates `τ.app A.V M` at `A = freeRightAction M X`, giving `τ.app (X × M) M`.

4. **Order of monoid multiplication in `WriterT w m` (Section 4, `calc-mts-with-cat-th.tex:588–600`)**:
   - *Source text*: From the right `M`-set action `(x, n)^m = (x, n · m)`, lines 592–600 derive `join z = z >>= \(c, m) -> c >>= \(x, n) -> return (x, n `mappend` m)` and state *"which is the multiplication in the monad `WriterT w m`, modulo some newtype contructor wrapping/unwrapping"*.
   - *Discrepancy*: Both Haskell's `Control.Monad.Trans.Writer` (`mtl`/`transformers`, where `m >>= k` accumulates `w `mappend` w'` with outer output `w` on the left and inner output `w'` on the right) and Mathlib's `WriterT.monad 1 (· * ·)` (`Mathlib.Control.Monad.Writer`) multiply the outer tag before the inner tag (`m · n`), corresponding to a left `M`-action `(x, n) ↦ (x, m · n)` or a right `Mᵐᵒᵖ`-action rather than a right `M`-action `(x, n)^m = (x, n · m)`. On any noncommutative monoid, the two multiplications differ.
   - *Counterexample & Formalization*: `Papers.arxiv_2503_20024.writerT_freeMonoid_bool_ne_left` and `Papers.arxiv_2503_20024.writerT_freeMonoid_bool_μ_ne_writerT` (`Papers/arxiv_2503_20024/WriterTransformer.lean`) construct the explicit witness on `FreeMonoid Bool` showing `((writerTMonad (FreeMonoid Bool) (ofTypeMonad Id)).μ.app PUnit ((PUnit.unit, FreeMonoid.of true), FreeMonoid.of false)).2 = FreeMonoid.of true * FreeMonoid.of false ≠ FreeMonoid.of false * FreeMonoid.of true` and that wrapping the translated multiplication with `WriterT.mk` differs from `(ofTypeMonad (WriterT (FreeMonoid Bool) Id)).μ.app PUnit`. In full generality, `writerTMonadOpIso` identifies `writerTMonad Mᵐᵒᵖ (ofTypeMonad m)` with `ofTypeMonad (WriterT M m)` for every `[Monoid M]`, and `writerTMonadIso` identifies `writerTMonad M (ofTypeMonad m)` directly with `ofTypeMonad (WriterT M m)` when `[CommMonoid M]`.

5. **Codomain typo in `g * f` composition diagram (Section 5, `calc-mts-with-cat-th.tex:660`)**:
   - *Source text*: In the display for `g * f` where `f : X × E → Y` and `g : Y × E → Z`, the final arrow labeled `g` prints codomain `X` instead of `Z`.
   - *Clarification*: As stated at lines 654–655, `g : Y × E → Z` and `g * f : X × E → Z`.
   - *Formalization*: `Papers.arxiv_2503_20024.EnvCat.compHom` takes `Hom X Y` and `Hom Y Z` to `Hom X Z` (`X.unop ⊗ E ⟶ Z.unop`).

6. **Functor order typo in `Reader` unit `η_X` (Section 5, `calc-mts-with-cat-th.tex:691`)**:
   - *Source text*: Prints `η_X : X → FUX = X^E`.
   - *Clarification*: Since `F` is the identity on objects and `U(X) = X^E`, the adjunction unit maps `X → UFX = X^E` (`η : Id_𝒞 → UF`).
   - *Formalization*: `Papers.arxiv_2503_20024.envAdjUnit` has type `𝟭 C ⟶ envFree C E ⋙ envForget C E`, with component `X ⟶ (E ⟹ X)`.

7. **Arrow label typo in `m^{\bar T}` naturality diagram (Section 5, `calc-mts-with-cat-th.tex:821`)**:
   - *Source text*: Labels the rightmost vertical arrow `TTY → TY` in the multiplication-naturality diagram as `t^T_Y`.
   - *Clarification*: This arrow is the monad multiplication `m^T_Y : TTY → TY` (matching `m^T_{X×E}` immediately to its left on line 820).
   - *Formalization*: `Papers.arxiv_2503_20024.liftFunctorToEnvCat_mu_naturality` uses `T.μ.app Y.unop`.
