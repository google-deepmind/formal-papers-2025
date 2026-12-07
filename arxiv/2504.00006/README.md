# Self-graphing equations (`arXiv:2504.00006v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Self-graphing equations*
- **Author(s)**: Samuel Allen Alexander
- **Copyright**: Copyright © 2025 Samuel Allen Alexander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00006 (`arXiv:2504.00006v1`); ACMS Conference Proceedings 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a formalization in Lean 4 of Samuel Allen Alexander's paper *Self-graphing equations* (`arXiv:2504.00006v1`, ACMS Conference Proceedings 2024). All definitions, lemmas, and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_00006`.

Specifically, the formalization covers:
1. **Notions of Equations and Glyphs (Sections 1–2)**:
   - Notions of equations `(A, Gr)` and glyphed notions of equations `(A, Gr, Gl)` over an arbitrary nonempty finite alphabet `A` (`NotionOfEquations`, `GlyphedNotionOfEquations`).
   - Rightward plane translation `shiftRight` and the character-by-character extension `glyphString` of character glyphs to strings `List A`, together with the self-graphing predicate `IsSelfGraphing`.
   - The introductory indicator-function construction (`trivial_indicator_graph`) showing why unrestricted real functions make the problem trivial.
2. **Computability Preliminaries & Main Theorem (Sections 3–4)**:
   - The canonical `ℕ`-indexed enumeration `partrecEnum` of all partial computable functions `ℕ →. ℕ`, Kleene's Recursion Theorem (`recursion_theorem`), and the $S_{mn}$ constant-index subclaim (`exists_total_computable_const_index`).
   - Gödel numberings (`IsGodelNumbering`) and the self-constraint condition (`IsSelfConstrained`).
   - The main theorem (`exists_selfGraphing_of_isSelfConstrained`): every self-constrained glyphed notion of equations over a nonempty finite alphabet admits a self-graphing equation.
3. **Concrete 47-Symbol Context (Section 5)**:
   - The 47-symbol mathematical alphabet `ConcreteSymbol` (26 lowercase letters, 10 digits, parentheses, `+`, `·`, `-`, `/`, `^`, `=`, `Π`, `_`, `∞`), a computable Gödel numbering `concreteGodelEquiv : List ConcreteSymbol ≃ ℕ`, and `100 × 100` pixel glyphs `pixelGlyphs` in `[0, 1]²` (including the explicit `+` glyph `plusBitmap`).
   - A formal expression and equation grammar (`ArithExpr`, `ArithEqn`), deterministic round-trip parser (`parseEqn_renderEqn`), real-valued semantics `evalExpr` with infinite products `∏' k : ℕ`, and the logical combinator gadgets (`=`, `≤` via `(u²)^(1/2)`, `∨` via multiplication, `¬` via `0^(E²)`, and `∃` via `Π_(v=0)^∞ (1 - 0^(E²))`).
   - Gödel's `β`-function arithmetization of primitive recursive functions and predicates (`exists_natFormula_of_primrec'`, `exists_natFormula_of_primrecPred_vec`), establishing unconditionally that the concrete pixel-glyphed notion of equations is self-constrained (`concreteGlyphedNotion_isSelfConstrained`) and admits a self-graphing equation (`exists_selfGraphing_concrete`).

## Module Map

- `Papers/arxiv_2504_00006.lean`: Root umbrella module importing and re-exporting all submodules.
- `Papers/arxiv_2504_00006/Defs.lean`: Core definitions (`NotionOfEquations`, `GlyphedNotionOfEquations`, `shiftRight`, `glyphString`, `IsSelfGraphing`, `partrecEnum`, `TotalComputable`, `IsGodelNumbering`, `IsSelfConstrained`).
- `Papers/arxiv_2504_00006/MainTheorem.lean`: Kleene's Recursion Theorem (`recursion_theorem`), the $S_{mn}$ constant-index lemma, the main theorem (`exists_selfGraphing_of_isSelfConstrained`), and a concrete `Bool` non-vacuity example.
- `Papers/arxiv_2504_00006/ConcreteSyntax.lean`: The 47-symbol alphabet `ConcreteSymbol`, pixel glyphs, expression/equation AST and parser, real-valued semantics, and Section 5 concrete equation examples.
- `Papers/arxiv_2504_00006/Arithmetization.lean`: First-order arithmetic over `ℕ` and Gödel's `β`-function arithmetization of primitive recursive functions and predicates.
- `Papers/arxiv_2504_00006/ConcreteContext.lean`: Arithmetization of bounded code evaluation and pixel lookup, self-constraint of `concreteGlyphedNotion bitmaps` (`concreteGlyphedNotion_isSelfConstrained`), and existence of a concrete self-graphing equation (`exists_selfGraphing_concrete`).
- `## Formalization Notes`: Formalization notes log.
