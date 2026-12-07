# Free Inverse Monoids Are Co-Context-Free (`arXiv:2511.00566v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional, `sorry`-free Lean 4 formalization of *Free inverse monoids are
co-context-free* (`arXiv:2511.00566v1`), proving under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) that the free inverse monoid of every finite rank has
co-context-free word problem and, equivalently, context-free co-word problem.

## Source & Attribution

- **Title**: *Free inverse monoids are co-context-free*
- **Authors**: Tara Macalister Brough, Marianne Johnson, Mark Kambites, and Carl-Fredrik Nyberg-Brodda
- **Copyright**: Copyright © 2025 Tara Macalister Brough, Marianne Johnson, Mark Kambites, and Carl-Fredrik Nyberg-Brodda (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2511.00566 (`arXiv:2511.00566v1`, 2025-11-01; LaTeX source in `fimcocf.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2511_00566.lean` and `Papers/arxiv_2511_00566/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and formalizing its definitions, grammars, lemmas, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, grammar constructions, and theorems of `arXiv:2511.00566v1` (Sections
1–4) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems, zero open-conjecture hypotheses, and zero omitted
sections:

- **Word and co-word problem theory** (`PaperLib/Computability/ContextFree/Closure.lean`,
  `PaperLib/Computability/ContextFree/WordProblem.lean`):
  - Closure of `Language.IsContextFree` under union, concatenation, Kleene star, word
    homomorphisms, post-first-delimiter involutive maps (`List.mapAfterFirstNone`), Bar-Hillel
    intersection with regular `DFA` languages (`Language.IsContextFree.inf_isRegular`), and inverse
    homomorphisms over finite alphabets (`Language.IsContextFree.preimage_flatMap`).
  - General monoid word problem $\mathrm{WP}(M, A) = \{u \# v^{\mathrm{rev}} : u =_M v\}$
    (`Monoid.wordProblem`), symmetric inverse-monoid word problem $\mathrm{WP}_{\mathrm{inv}}(M,
    X^\pm) = \{u \# v^{-1} : u =_M v\}$ (`InverseMonoid.symmWordProblem`), inverse-monoid co-word
    problem $\mathrm{coWP}(M, X^\pm) = \{u \# v^{-1} : u \neq_M v\}$
    (`InverseMonoid.coWordProblem`), regularity of the malformed-delimiter complement, equivalence
    between co-context-freeness of the word problem and context-freeness of the co-word problem,
    invariance under change of finite generating set, and context-freeness of the co-word problem
    of finitely generated free groups (`FreeGroup.isContextFree_coWordProblem`).
- **Munn trees and the Scheiblich–Munn theorem**
  (`PaperLib/GroupTheory/FreeInverseMonoid/MunnTree.lean`):
  - The Cayley graph `FreeGroup.cayleyGraph` of `FreeGroup`, positive-oriented edges
    `FreeGroup.letterEdge`, word-level Munn subgraphs and edge/vertex sets (`munnSubgraphWord`,
    `munnEdgesWord`, `munnVertsWord`), Scheiblich's normal form, injectivity of
    `FreeInverseMonoid.toExelMonoid`, Munn's theorem (`mk_ofList_eq_iff_munnSubgraph`,
    `mk_ofList_eq_iff_munnEdges`, `mk_ofList_eq_iff_munnVerts`), well-defined element-level Munn
    trees and product formula, idempotent characterization (`isIdempotentElem_iff_toFreeGroup_eq_one`,
    `even_length_of_isIdempotentElem`), and first/last geodesic-visit decompositions.
- **Idempotents avoiding a rooted branch and the main grammar $\Gamma$**
  (`Papers/arxiv_2511_00566/Idempotents.lean`, `Papers/arxiv_2511_00566/MainResult.lean`, in
  `namespace Papers.arxiv_2511_00566`):
  - Explicit context-free grammars for $L(\mathcal{E})$ (`idempotentCFG`, `language_idempotentCFG`)
    and $L(\mathcal{E}_x)$ (`avoidingIdempotentCFG`, `language_avoidingIdempotentCFG`).
  - Decomposition $\mathrm{coWP}(\mathrm{FIM}(X), X^\pm) = K_1 \cup K_2 \cup
    \mathrm{coWP}(\mathrm{FG}(X), X^\pm)$ (`coWordProblem_eq_union`), slice characterization
    $K_1 = \bigcup_{m, n} K_{m, n}$ (`edgeDiffLanguageLeft_eq_iUnion_edgeDiffSlice`), explicit
    context-free grammar $\Gamma$ generating $K_1$ (`edgeDiffCFG`, `language_edgeDiffCFG`),
    symmetry giving context-freeness of $K_2$, and the main theorem across all finite generating
    sets and ranks (`isContextFree_coWordProblem`, `isCoContextFree_symmWordProblem`,
    `isCoContextFree_wordProblem`, `isCoContextFreeMonoid`, `isCoContextFreeMonoid_fin`).

## Section-to-Module Mapping

| Paper section (`fimcocf.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| Section 1 (Introduction, lines 54–67) | `PaperLib/Computability/ContextFree/WordProblem.lean`, `Papers/arxiv_2511_00566/MainResult.lean` | `Monoid.wordProblem`, `InverseMonoid.symmWordProblem`, `InverseMonoid.coWordProblem`, `InverseMonoid.isCoContextFree_symmWordProblem_iff`, `InverseMonoid.isCoContextFree_symmWordProblem_iff_isContextFree_coWordProblem`, `InverseMonoid.isContextFree_coWordProblem_iff_of_generating`, `Monoid.IsCoContextFreeMonoid` |
| Section 2 (Preliminaries, lines 74–79) | `PaperLib/GroupTheory/FreeInverseMonoid/MunnTree.lean` | `FreeGroup.cayleyGraph`, `FreeInverseMonoid.munnSubgraphWord`, `FreeInverseMonoid.munnEdgesWord`, `FreeInverseMonoid.mk_ofList_eq_iff_munnSubgraph`, `FreeInverseMonoid.mk_ofList_eq_iff_munnEdges`, `FreeInverseMonoid.munnEdges`, `FreeInverseMonoid.mem_munnEdges_mul` |
| Section 3 (Idempotents avoiding a rooted branch, Lemma 3.1 `\label{idpt}`, lines 82–105) | `Papers/arxiv_2511_00566/Idempotents.lean` | `Papers.arxiv_2511_00566.AvoidsBranch`, `Papers.arxiv_2511_00566.idempotentLanguage`, `Papers.arxiv_2511_00566.avoidingIdempotentLanguage`, `Papers.arxiv_2511_00566.idempotentCFG`, `Papers.arxiv_2511_00566.language_idempotentCFG`, `Papers.arxiv_2511_00566.avoidingIdempotentCFG`, `Papers.arxiv_2511_00566.language_avoidingIdempotentCFG` |
| Section 4 (Main Result, Theorem 4.1, Equations (1)–(8), lines 106–154) | `Papers/arxiv_2511_00566/MainResult.lean` | `Papers.arxiv_2511_00566.edgeDiffLanguageLeft`, `Papers.arxiv_2511_00566.edgeDiffLanguageRight`, `Papers.arxiv_2511_00566.coWordProblem_eq_union`, `Papers.arxiv_2511_00566.edgeDiffSlice`, `Papers.arxiv_2511_00566.edgeDiffLanguageLeft_eq_iUnion_edgeDiffSlice`, `Papers.arxiv_2511_00566.edgeDiffCFG`, `Papers.arxiv_2511_00566.language_edgeDiffCFG`, `Papers.arxiv_2511_00566.isContextFree_coWordProblem`, `Papers.arxiv_2511_00566.isCoContextFree_symmWordProblem`, `Papers.arxiv_2511_00566.isCoContextFree_wordProblem`, `Papers.arxiv_2511_00566.isCoContextFreeMonoid`, `Papers.arxiv_2511_00566.isCoContextFreeMonoid_fin` |

## Formalization Notes

None.
