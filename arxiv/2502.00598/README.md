# Strong Marker Sets and Applications (`arxiv-2502.00598`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, **standard Lean axioms** Lean 4 (`v4.36.0`, `module` system) formalization of
Su Gao and Tianhao Wang, *"Strong Marker Sets and Applications"* (`arXiv:2502.00598v1`, staged at
`main.tex`).

## Source & Attribution

- **Title**: *Strong marker sets and applications*
- **Author(s)**: Su Gao and Tianhao Wang
- **Source**: [https://arxiv.org/abs/2502.00598v1](https://arxiv.org/abs/2502.00598v1) (`arXiv:2502.00598v1`, 2025-02-01)
- **Copyright**: Copyright © 2025 Su Gao and Tianhao Wang (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2502_00598.lean` and `Papers/arxiv_2502_00598/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Architecture & Module Map

### Layer 3 — Reusable `PaperLib` Infrastructure

- `PaperLib.Combinatorics.Grid.IntRect` (`PaperLib/Combinatorics/Grid`):
  generalized integer rectangles `Combinatorics.Grid.GenIntRect`, side cardinalities/lengths,
  canonical corner enumerations, coordinate projections (`dropCoord`) and insertions
  (`insertCoord`), extended $\ell_\infty$ set distances (`setLInfDist`), and the grid-division
  theorem (`exists_partition_sdiff_genIntRect_finset`).
- `PaperLib.SetTheory.Descriptive.BernoulliFreePart`
  (`PaperLib/SetTheory/Descriptive`): the free part `Descriptive.addFreePart` of the
  Bernoulli shift action on `A ^ G`, continuity of `freeShift`, orbit equivalence (`SameOrbit`) and
  orbit $\ell_\infty$-distance (`orbitDist`), Schreier graphs (`schreierGraph`, `stdSchreierGraph`),
  and nontriviality of $F(2^{\mathbb{Z}^n})$ (`nontrivial_addFreePart_bool_intVec`).
- `PaperLib.SetTheory.Descriptive.ClopenMarker`
  (`PaperLib/SetTheory/Descriptive`): proof (under standard Lean axioms) of the Gao–Jackson basic clopen
  marker lemma (`Descriptive.exists_clopen_marker_bool_intVec`, `lem:basic2`) and finite
  clopen separated partitions (`Descriptive.exists_clopen_partition_orbitDist_ge`).
- `PaperLib.SetTheory.Descriptive.MarkerRegions`
  (`PaperLib/SetTheory/Descriptive`): proof (under standard Lean axioms) of the Gao–Jackson rectangular
  marker regions theorem (`Descriptive.exists_clopen_rect_region_map_bool_intVec`,
  `lem:basicmarker`) with side cardinalities $d$ or $d + 1$.

### Layer 4 — `Papers/arxiv_2502_00598/`

Re-exported via `Papers/arxiv_2502_00598.lean` (`Papers.arxiv_2502_00598`):

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Lemma 1.1 (Introduction; restated as Lemma 4.3 in Section 4; `lem:basic2`, [GJ15, Lemma 2.1]) | `PaperLib.SetTheory.Descriptive.ClopenMarker` | `Descriptive.exists_clopen_marker_bool_intVec` |
| Theorem 1.2 (Introduction; proved as Theorem 4.1 in Section 4; `thm:main`) | `StrongMarkerShift` | `Papers.arxiv_2502_00598.thm_main` |
| Theorem 1.3 (Introduction; proved as Theorem 6.7 in Section 6.3; `thm:maingen`) | `StrongMarkerMainGen` | `Papers.arxiv_2502_00598.thm_maingen` |
| Lemma 3.1 (`lem:1direction`) | `Packaging` | `Papers.arxiv_2502_00598.lem_1direction`, `lem_1direction_of_sideLen` |
| Lemma 3.2 (`lem:dim1packagingandspacing`) | `Packaging` | `Papers.arxiv_2502_00598.lem_dim1packagingandspacing` |
| Lemma 3.3 (`lem:1directionmultiple`) | `Packaging` | `Papers.arxiv_2502_00598.lem_1directionmultiple` |
| Lemma 3.4 (`lem:division`) | `Packaging` | `Papers.arxiv_2502_00598.lem_division` |
| Theorem 3.5 (`thm:strongZn`) | `StrongMarkerZn` | `Papers.arxiv_2502_00598.thm_strongZn`, `thm_strongZn_of_sideLen` |
| Theorem 4.1 (Section 4; `thm:main`, matching Introduction Theorem 1.2) | `StrongMarkerShift` | `Papers.arxiv_2502_00598.thm_main` |
| Lemma 4.2 (`lem:basicmarker`, [GJ15, Theorem 3.1]) | `PaperLib.SetTheory.Descriptive.MarkerRegions` | `Descriptive.exists_clopen_rect_region_map_bool_intVec` |
| Lemma 4.3 (Section 4 restatement of Lemma 1.1; `lem:basic2`, [GJ15, Lemma 2.1]) | `PaperLib.SetTheory.Descriptive.ClopenMarker` | `Descriptive.exists_clopen_marker_bool_intVec` |
| Theorem 5.1 (`thm:coloring`, [GWW25]) | `Applications` | `Papers.arxiv_2502_00598.thm_coloring` |
| Theorem 5.2 (`thm:tree`) | `Applications` | `Papers.arxiv_2502_00598.thm_tree` |
| Lemma 6.1 (`lem:1directiongen`) | `GeneralPackages` | `Papers.arxiv_2502_00598.lem_1directiongen`, `lem_1directiongen_of_sideLen` |
| Lemma 6.2 (`lem:1directiongenmultiple`) | `GeneralPackages` | `Papers.arxiv_2502_00598.lem_1directiongenmultiple`, `lem_1directiongenmultiple_of_sideLen` |
| Theorem 6.3 ($\mathbb{Z}^n$ version; first `thm:strongZngen` in Section 6.1) | `StrongMarkerZnGen` | `Papers.arxiv_2502_00598.thm_strongZngen`, `thm_strongZngen_of_sideLen` |
| Theorem 6.4 ($F(2^{\mathbb{Z}^n})$ version; second `thm:strongZngen` in Section 6.1) | `StrongMarkerMainGen` | `Papers.arxiv_2502_00598.thm_strongZngen_shift` |
| Lemma 6.5 (`lem:1directionslanted`) | `GeneralPackages` | `Papers.arxiv_2502_00598.lem_1directionslanted` |
| Lemma 6.6 (`lem:1directionslanted2`) | `GeneralPackages` | `Papers.arxiv_2502_00598.lem_1directionslanted2` |
| Theorem 6.7 (Section 6.3; `thm:maingen`, matching Introduction Theorem 1.3) | `StrongMarkerMainGen` | `Papers.arxiv_2502_00598.thm_maingen` |
| Lemma 6.8 (`lem:hit`) | `StrongMarkerZnGen` | `Papers.arxiv_2502_00598.lem_hit` |
| Corollary 6.9 (Section 6.4, [GWW25]) | `StrongMarkerMainGen` | `Papers.arxiv_2502_00598.cor_coloring_gen` |
| Corollary 6.10 (Section 6.4, [GWW25]) | `StrongMarkerMainGen` | `Papers.arxiv_2502_00598.cor_coloring_dim2` |

Supporting helper modules: `StrongMarkerShiftCore` (parameter sequences, 1D block selection, ancestor
counting, and locally constant inductive step construction), `SchreierApplicationsCore` (edge
quotient topology, continuous proper edge coloring reduction, and clopen tree section construction),
and `StrongMarkerMainGenCore` (slanted $\delta$-core marker layers and axial upper-face hitting).

## Formalization Notes

- **Disambiguated source numbering and labels in `main.tex`**:
  - *Introduction vs. main text*: Lemma 1.1 is restated as Lemma 4.3 (`lem:basic2`); Theorem 1.2
    is the introduction statement of Theorem 4.1 (`thm:main`); Theorem 1.3 is the introduction
    statement of Theorem 6.7 (`thm:maingen`).
  - *Colliding label `thm:strongZngen`*: In `main.tex` Section 6.1, both Theorem 6.3 (the
    $\mathbb{Z}^n$ general-multiples theorem) and Theorem 6.4 (the $F(2^{\mathbb{Z}^n})$
    general-multiples theorem) carry `\label{thm:strongZngen}`. They are formalized separately as
    `thm_strongZngen` (and `thm_strongZngen_of_sideLen`) in `StrongMarkerZnGen.lean` and
    `thm_strongZngen_shift` in `StrongMarkerMainGen.lean`.
- **Minor generalizations**:
  - `lem_1direction`, `thm_strongZn`, `lem_1directiongen`, `lem_1directiongenmultiple`, and
    `thm_strongZngen` are proved both in the sharper `sideCard` form matching the inductive
    proofs and in the literal `sideLen` form (`*_of_sideLen`).
  - `lem_1directionmultiple` omits the unused pairwise-disjointness hypothesis on `P`,
    `lem_division` allows arbitrary `GenIntRect n` and finite sets `S` (including empty `S`),
    `thm_strongZngen` allows `m : Fin n → ℕ`, and `thm_maingen` / `cor_coloring_gen` omit the
    unused hypothesis that `S` generates $\mathbb{Z}^n$.
- **Axioms**: Every declaration depends only on standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

## Verification

```bash
lake build \
  PaperLib.Combinatorics.Grid.IntRect \
  PaperLib.SetTheory.Descriptive.BernoulliFreePart \
  PaperLib.SetTheory.Descriptive.ClopenMarker \
  PaperLib.SetTheory.Descriptive.MarkerRegions
lake exe runLinter --no-build \
  PaperLib.Combinatorics.Grid.IntRect \
  PaperLib.SetTheory.Descriptive.BernoulliFreePart \
  PaperLib.SetTheory.Descriptive.ClopenMarker \
  PaperLib.SetTheory.Descriptive.MarkerRegions
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2502_00598'
```
