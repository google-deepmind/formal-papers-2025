# Presentations for Monoids of Endomorphisms of a Star Graph (`arXiv:2501.00222v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Presentations for monoids of endomorphisms of a star graph*
- **Author(s)**: Vitor H. Fernandes, Jörg Koppitz, Tiwadee Musunthia
- **Copyright**: Copyright © 2024 Vitor H. Fernandes, Jörg Koppitz, Tiwadee Musunthia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00222 (`arXiv:2501.00222v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Vítor H. Fernandes, Jörg Koppitz, and Tiwadee Musunthia, *"Presentations for monoids of endomorphisms of a star graph"* (`arXiv:2501.00222v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific declarations live inside `namespace Papers.arxiv_2501_00222`, built atop reusable graph-endomorphism and transformation-monoid foundations in `PaperLib`.

## Module Map

### `PaperLib` Foundations

| Module | Contents |
|:--- |:--- |
| `PaperLib.Combinatorics.SimpleGraph.Endomorphism` | Endomorphism, strong endomorphism, weak endomorphism, strong-weak endomorphism, and automorphism submonoids of a `SimpleGraph`, inclusion lattice, regularity definitions, and `SimpleGraph.starGraph` incidence characterization. |
| `PaperLib.GroupTheory.Semigroup.MonoidPresentation` | Monoid presentations (`Monoid.IsPresentation`), Cayley-graph presentation criteria (Proposition 1.1 & Theorem 1.2), monoid rank (`Monoid.rank`), and zero-fixing transformation submonoid `Semigroup.zeroFixSubmonoid`. |
| `PaperLib.GroupTheory.Semigroup.SymmetricPresentation` | Moore's two-generator presentation and rank `rank(Sym(Fin n)) = 2` for `3 ≤ n` (`rank(Sym(Fin 2)) = 1`). |
| `PaperLib.GroupTheory.PartialTransformation.Generation` | Finite unit criteria, zero-fixing isomorphism `PartialTransformation X ≃* zeroFixSubmonoid (Option X) none`, and standard finite generating sets and ranks for `(Function.End (Fin m))ᵐᵒᵖ` and `PartialTransformation (Fin m)`. |

### `Papers.arxiv_2501_00222` Modules

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2501_00222.Descriptions` | Section 2 (Theorem 2.1) | Transformation-monoid identifications (`End S_n ≅ T₀(Ω_n)`, `sEnd S_n = End S_n`, `swEnd S_n`, `wEnd S_n ≅ PT₀(Ω_n)`), exact cardinalities, `n = 1, 2` characterizations, `Aut S_n = Sym₀(Ω_n)`, strict inclusion chain for `3 ≤ n`, and von Neumann regularity. |
| `Papers.arxiv_2501_00222.Generators` | Section 2 | Generators `a₀, b₀, e₀, c₀, z, z₀` and generating-set theorems for `T₀(Ω_n)`, `PT₀(Ω_n)`, `End S_n`, `swEnd S_n`, and `wEnd S_n` (`3 ≤ n`). |
| `Papers.arxiv_2501_00222.Ranks` | Section 2 (Theorem 2.2) | Minimal generating sets and exact monoid ranks for `4 ≤ n` (`rank(End S_n) = 4`, `rank(swEnd S_n) = 5`, `rank(wEnd S_n) = 5`) and for `n = 3` (`rank(End S_3) = 2`, `rank(swEnd S_3) = 3`, `rank(wEnd S_3) = 3`). |
| `Papers.arxiv_2501_00222.Presentations` | Section 3 (Theorems 3.1 & 3.2) | Monoid presentations of `End S_n` (`⟨a₀, b₀, e₀, z | R, ...⟩`, Theorem 3.1) and `swEnd S_n` (`⟨a₀, b₀, e₀, z, z₀ | Q, ...⟩`, Theorem 3.2) for `4 ≤ n`. |
| `Papers.arxiv_2501_00222.WeakAndSmallPresentations` | Section 3 (Theorem 3.3) | Lifting a presentation `⟨a₀, b₀, e₀, c₀ | S⟩` of `PT₀(Ω_n)` to `⟨a₀, b₀, e₀, c₀, z | S, ...⟩` for `wEnd S_n` (`4 ≤ n`, Theorem 3.3). |
| `Papers.arxiv_2501_00222.SmallPresentations` | Section 3 | Explicit finite presentations of `End S_3` (order `6`), `swEnd S_3` (order `9`), and `wEnd S_3` (order `17`). |

## Formalized Results

- **Section 1 (Preliminaries on presentations)**:
  - Proposition 1.1: `Monoid.isPresentation_iff_of_closure_eq_top`
  - Theorem 1.2 (Guess-and-Prove method): `Monoid.isPresentation_of_card_le`
- **Section 2 (Descriptions, regularity, generators, and ranks)**:
  - Monoid descriptions & isomorphism equivalences: `starGraph_strongEndMonoid_eq_endMonoid`, `mem_starGraph_endMonoid_iff`, `mem_starGraph_weakEndMonoid_iff`, `mem_starGraph_strongWeakEndMonoid_iff`, `starGraph_endMonoid_mulEquiv_starTZero`, `starGraph_weakEndMonoid_mulEquiv_starPTZero`, `starGraph_autSubmonoid_eq_starSymZero`
  - Cardinalities & `n = 1, 2` cases: `card_starGraph_endMonoid`, `card_starGraph_strongWeakEndMonoid`, `card_starGraph_weakEndMonoid`, `starGraph_endMonoid_eq_top_of_le_two`, `starGraph_weakEndMonoid_eq_top_of_le_two`, `starGraph_strongWeakEndMonoid_eq_top_of_le_two`
  - Strict inclusion chain (`3 ≤ n`): `starGraph_autSubmonoid_lt_endMonoid`, `starGraph_endMonoid_lt_strongWeakEndMonoid`, `starGraph_strongWeakEndMonoid_lt_weakEndMonoid`
  - Theorem 2.1 (Regularity): `isRegular_starGraph_endMonoid`, `isRegular_starGraph_strongEndMonoid`, `isRegular_starGraph_strongWeakEndMonoid`, `isRegular_starGraph_weakEndMonoid`
  - Theorem 2.2 (Generating sets and ranks): `closure_starTZero_gens`, `closure_starPTZero_gens`, `closure_starGraph_endMonoid_gens`, `closure_starGraph_strongWeakEndMonoid_gens`, `closure_starGraph_weakEndMonoid_gens`, `rank_starGraph_endMonoid`, `rank_starGraph_strongWeakEndMonoid`, `rank_starGraph_weakEndMonoid`, `rank_starGraph_endMonoid_three`, `rank_starGraph_strongWeakEndMonoid_three`, `rank_starGraph_weakEndMonoid_three`
- **Section 3 (Presentations)**:
  - Theorem 3.1: `isPresentation_starGraph_endMonoid`
  - Theorem 3.2: `isPresentation_starGraph_strongWeakEndMonoid`
  - Theorem 3.3: `isPresentation_starGraph_weakEndMonoid`
  - Small case (`n = 3`): `isPresentation_starGraph_endMonoid_three`, `isPresentation_starGraph_strongWeakEndMonoid_three`, `isPresentation_starGraph_weakEndMonoid_three`

## Scope

Every theorem in `Papers.arxiv_2501_00222` and its supporting `PaperLib` modules is proved completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
