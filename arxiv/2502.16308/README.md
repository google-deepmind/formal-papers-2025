# Formalization of *"On the classification of CW complexes with prescribed links"* (`arXiv:2502.16308v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sylvain Barré and Mikaël Pichot, *"On the classification of CW complexes with prescribed links"* (`arXiv:2502.16308v1`, 2025).

## Source & Attribution

- **Title**: *On the classification of CW complexes with prescribed links*
- **Author(s)**: Sylvain Barré, Mikaël Pichot
- **Copyright**: Copyright © 2025 Sylvain Barré, Mikaël Pichot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.16308 (`arXiv:2502.16308v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2502_16308` are formally verified in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, and `Quot.sound`) with zero `sorry`s and zero external axiomatizations.

Every mathematical construction, example, and classification claim compiled in `arXiv:2502.16308v1` is formalized and proved:

1. **Classification of single-vertex Möbius–Kantor complexes (§0, §1, §2)**:
   Every single-vertex Möbius–Kantor polygonal complex (whose vertex link is isomorphic to the Möbius–Kantor graph $\mathrm{GP}(8, 3)$) is combinatorially isomorphic to a unique canonical complex `mk27Complex i` ($i : \mathrm{Fin}\ 27$), yielding exact bijections between combinatorial isomorphism classes and `Fin 27` (`card_wiredMK_isoClasses : ... = 27`), and between positively oriented classes and `Fin 13` (`card_wiredMK_positive_isoClasses : ... = 13`), together with topological $2$-dimensional CW realizations (`Topology.CWComplex` with $1$ $0$-cell, $8$ $1$-cells, $8$ $2$-cells, and no higher cells).
2. **All $27$ complexes and the Section 2 presentation example (§1, §2)**:
   Verbatim verification of all $27$ $3 \times 8$ wired-face tables $V_1, \ldots, V_{27}$ (`mk27PaperPairs_eq_section1`), pairwise non-isomorphism (`pairwise_non_iso_mk27`), general wired-complex theory (`Wire`, `wireCompat`, `WiredComplex`, `searchCompleteWired`), translation to `PresentationComplex`, and identification of the Section 2 `[[1,1,2], ..., [7,7,8]]` example with $V_6$ (`mk27Complex 5`, `mk27PositiveComplex 2`).
3. **The $7$-vertex, $45$-face $\tilde B_2$ complex (§3)**:
   Exact presentation from Figure 2 (`tildeB2Complex`), Figure 1/Figure 2 corner-and-germ consistency (`tildeB2_fig1_fig2_consistent`), and explicit vertex-link isomorphisms identifying the two black/red links with the symplectic generalized quadrangle $W(2)$ (`symplecticQuadrangleGraph`) and the five colored links with $K_{3,3}$ (`isPolygonalLComplex_tildeB2Complex`).
4. **The $24$-vertex, $192$-face Möbius–Kantor complex (§4)**:
   Closed-form construction (`largeMKComplex`), verbatim match with all $192$ triples `[[0,20,10], ..., [717,705,127]]`, proof of `IsMoebiusKantorComplex largeMKComplex`, positive orientation, path connectedness, and transitive $\mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$ symmetry.

Informal historical remarks in §0, §3, and §4 regarding the open flat-closing conjecture, aborted multi-vertex searches, external CAT(0)/universal-cover building geometry theorems cited for motivation (`\cite{rd,chambers,surgery}`), and C++ execution timing lie outside the paper's formal claims and are not formalized here.

## Module Map

All modules reside in `Papers/arxiv_2502_16308/` under `namespace Papers.arxiv_2502_16308` and are re-exported by `Papers/arxiv_2502_16308.lean`:

| Module | Contents | Source section |
| :--- | :--- | :--- |
| `LinkComplex.lean` | `PolygonalComplexIso`, `serreGraphIsoToSimpleGraphIso`, `HasLinkGraph`, `IsPolygonalLComplex`, `AdmitsPositiveOrientation`, re-exporting `TauCeti.SerreGraph.Iso` and `TauCeti.PolygonalComplex.Realization` | §0, §2 |
| `MoebiusKantorGraph.lean` | `moebiusKantorGraph` ($\mathrm{GP}(8, 3)$), `moebiusKantorCyclicGraph`, order-$96$ automorphism group `mkAutEquiv`, $2$-arc-transitivity, $5$ pair orbits, `IsMoebiusKantorComplex` | §0, §2 |
| `WiredComplex.lean` | `Wire`, `wireCompat`, `WiredComplex`, `searchCompleteWired`, `PresentationComplex`, `sec2WiredMK`, `sec2PresentationComplex`, `WiredMK` | §2 |
| `LargeComplex.lean` | `largeMKComplex` ($24$ vertices, $192$ edges, $192$ faces), `largeVertexLinkIso`, `isMoebiusKantorComplex_largeMKComplex`, `largeGeometricRealization` | §4 |
| `TwentySevenComplexes.lean` | `mk27Complex`, `mk27PaperPairs_eq_section1`, `mk27PositiveComplex`, `admitsPositiveOrientation_mk27_iff`, `mkWiredInvariant`, `pairwise_non_iso_mk27` | §0, §1 |
| `TildeB2Complex.lean` | `tildeB2Complex` ($7$ vertices, $45$ faces), $W(2)$ and $K_{3,3}$ link invariants, `isPolygonalLComplex_tildeB2Complex`, `tildeB2_fig1_fig2_consistent` | §3 |
| `ExhaustiveSearch.lean` | Orbit-reduced search invariant (`SearchInv`), leaf certificates, and completeness `exists_iso_mk27Complex_of_wiredMK` | §0, §2 |
| `ClassificationTheorem.lean` | `existsUnique_iso_mk27Complex_of_isMoebiusKantorComplex`, `card_wiredMK_isoClasses`, `card_wiredMK_positive_isoClasses`, Section 2 identification, CW cell counts | §0, §1, §2 |

## Formalization Notes

See [Formalization Notes](#formalization-notes): `None.`

Sylvain Barré and Mikaël Pichot, *"On the classification of CW complexes with prescribed links"* (`arXiv:2502.16308v1`, `main.tex`).
