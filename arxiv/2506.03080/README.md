# Hypergraphs Accumulate Infinitely Often

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Conlon and Bjarne Schülke, *"Hypergraphs accumulate infinitely often"* (`arXiv:2506.03080`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Hypergraphs accumulate infinitely often*
- **Authors**: David Conlon, Bjarne Schülke
- **Source**: https://arxiv.org/abs/2506.03080 (`arXiv:2506.03080v1`)

None.

## Source & Attribution

- **Title**: *Hypergraphs accumulate infinitely often*
- **Author(s)**: David Conlon, Bjarne Schülke
- **Copyright**: Copyright © 2025 David Conlon, Bjarne Schülke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03080 (`arXiv:2506.03080`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes every compiled definition, construction, preliminary theorem, and main result in `arXiv:2506.03080` under standard Lean axioms:

- **Section 2 (Preliminaries)**:
  - Hypergraph supersaturation (copy density, uniform blow-up invariance, homomorphism-quotient family invariance, and linear one-vertex blow-up supersaturation; `\label{thm:supersaturation}`) is formalized under standard Lean axioms in `PaperLib.Combinatorics.Hypergraph.Supersaturation` (`exists_supersaturation_single`, `singleTuranDensity_uniformBlowup`, `homTuranDensity_eq_singleTuranDensity`, `exists_embeds_blowupVertex_ceil`).
  - $k$-uniform hypergraph expansions $G_s^{(k)}$ and Mubayi's (2006) Turán density formula `\label{thm:expansion}` are formalized under standard Lean axioms in `PaperLib.Combinatorics.Hypergraph.Expansion` (`SimpleGraph.uniformExpansion`, `SimpleGraph.singleTuranDensity_uniformExpansion_top_fin_eq_prod`).
- **Section 3 (Constructions, Part I, and Part II)**:
  - Ladders $L_\ell^{(k)}$, zycles $Z_\ell^{(k)}$, ladder-zycles $LZ^{(k)}(m, \ell)$, glued ladders $GL^{(k)}(s; \ell_1, \dots, \ell_{\binom{s}{2}})$ and $GL^{(k)}(s, \ell)$, and glued ladder-zycles $GLZ^{(k)}(s, m, \ell)$, with embedding monotonicity, zycle-cycling homomorphisms, and $K_M^{(k)}$-colorings.
  - Part I: identification $GL^{(k)}(s, 1) \cong G_s^{(k)}$, base strict inequality $\pi(GL(s, 1)) < \pi(GL(s, 2))$ via the two-level balanced partite witness, inductive strict monotonicity $\pi(GL(s, \ell)) < \pi(GL(s, \ell + 1))$, convergence to $\alpha_s < 1$, and strict growth $\exists s' > s, \alpha_s < \alpha_{s'}$.
  - Part II: blow-up, pigeonhole, and zycle-cycling homomorphism into dense $k$-graphs, matching upper and lower bounds, and the family Turán density identity $\pi(\{GLZ(s, i, m) : i \ge 1, m \ge 2\}) = \alpha_s$.
- **Section 1 (Main Theorems)**:
  - Extended accumulation theorem (`infinite_exists_seq_turanDensity_accPt` and `infinite_exists_seq_and_family_turanDensity_accPt`), infinitely many accumulation points of $\Pi^{(k)}$ in $[0, 1)$ (`infinite_accPt_turanDensitySpectrum`), and existence of an accumulation point (`exists_accPt_turanDensitySpectrum`), plus concrete non-vacuity domain witness `alphaLimit 3 4 ∈ Set.Ioo (2 / 9) 1` (`alphaLimit_three_four_mem_Ioo`).

## Module Overview

All paper-specific Lean declarations reside strictly inside `namespace Papers.arxiv_2506_03080` and are re-exported by `Papers/arxiv_2506_03080.lean`:

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/Hypergraph/Expansion.lean` | Section 2 | Reusable `SimpleGraph.uniformExpansion` carrier and proof of Mubayi's theorem (`SimpleGraph.singleTuranDensity_uniformExpansion_top` and product form) |
| `Papers/arxiv_2506_03080/Constructions.lean` | Section 3 | `ladder`, `zycle`, `ladderZycle`, `gluedLadder`, `uniformGluedLadder`, `gluedLadderZycle`, embeddings, and homomorphisms |
| `Papers/arxiv_2506_03080/PartOne.lean` | Section 3 (Part I) | `GL(s, 1) ≅ G_s^{(k)}`, base witness $\pi(GL(s, 1)) < \pi(GL(s, 2))$, inductive step $\pi(GL(s, \ell)) < \pi(GL(s, \ell + 1))$, `alphaLimit`, `alphaLimit_lt_one`, and growth in `s` |
| `Papers/arxiv_2506_03080/PartTwo.lean` | Section 3 (Part II) | `glzFamily`, dense blow-up + pigeonhole + zycle-cycling homomorphism (`exists_gluedLadderZycle_isHom_of_dense`), and `turanDensity_glzFamily_eq` |
| `Papers/arxiv_2506_03080/Main.lean` | Sections 1 & 3 | `turanDensity_glzFamily_eq_alphaLimit`, `infinite_exists_seq_turanDensity_accPt`, `infinite_exists_seq_and_family_turanDensity_accPt`, `infinite_accPt_turanDensitySpectrum`, `exists_accPt_turanDensitySpectrum`, and `alphaLimit_three_four_mem_Ioo` |
