# Formalization of *The Chromatic Tiling Theorem* (`arXiv:2501.00892`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
namespace `Papers.arxiv_2501_00892` of Robin Jackson's preprint *The Chromatic Tiling Theorem:
Scaling Laws and the Separation Dimension of Fractal Partitions*.

## Formalization Notes

Formalization notes and compiling Euclidean counterexamples for Robin Jackson, *The Chromatic
Tiling Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions* (`arXiv:2501.00892`,
`Chromatic_Tiling_Theorem.tex`).

### 1. Canonical Sierpiński Carpet Partitions (`\label{prop:carpet_is_grp}`, lines 175–187)

- **Compiled statement (`arXiv:2501.00892`)**: Proposition 3.1
  states that for every level `k ∈ ℕ`, the canonical `8^k`-tile partition `T_k` of the planar
  Sierpiński carpet `S` into closed squares of side `3^(-k)` is a geometrically regular partition
  (GRP) in the sense of Definition 2.4, and its proof asserts in (ii)–(iii)
  that the separation set `S(T_k)` is a grid of Cantor sets whose interfaces `I_{ij}` are
  self-similar Cantor sets.
- **Note**:
  1. For `k = 0`, `T_0 = {S}` is a literal GRP (`isGeomRegularPartition_sierpinskiCarpetTiling_zero`).
     For every `k ≥ 1`, `T_k` satisfies all other conditions of Definition 2.4 (`S` is Hausdorff
     Ahlfors `(log 8 / log 3)`-regular, `T_k` is an `8^k`-tile partition with uniform ball radii
     `3^(-(k+1))` and `3^(-k)`, and `S(T_k)` is Hausdorff Ahlfors `1`-regular), yet fails literal
     Interface Substantiality (`\label{def:grp}`(iii)): corner-adjacent tiles such as
     `(3^(k-1), 3^(k-1) - 1)` and `(3^(k-1) - 1, 3^(k-1))` intersect at the single point
     `(1/3, 1/3)`, and every open ball `S(T_k) ∩ B((1/3, 1/3), c * rMin)` contains separation-set
     points outside one of the two tiles.
  2. In addition, the separation set `S(T_k)` contains full closed line segments of length `3^(-k)`
     along shared edges of level-`k` squares (such as `{3^(-k)} × [0, 3^(-k)]`), rather than only
     Cantor sets.
- **Formalized counterexamples (`Papers/arxiv_2501_00892/Errata.lean`)**:
  - `Papers.arxiv_2501_00892.erratum1_sierpinskiCarpetTiling_not_grp`
  - `Papers.arxiv_2501_00892.erratum1_sierpinskiCarpet_full_assumptions`
  - `Papers.arxiv_2501_00892.erratum1_separationSet_contains_segment`
- **Resolution in formalization**:
  - `Papers.arxiv_2501_00892.sierpinskiCarpetTiling_edgeAdjacent_substantial` proves interface
    substantiality at radius `(1/2) * 3^(-(k+1))` for all distinct level-`k` tiles with nontrivial
    intersection (`(t₁ ∩ t₂).Nontrivial`, i.e., edge-adjacent pairs).
  - `Papers/arxiv_2501_00892/CarpetCyclicGRP.lean` constructs `carpetCyclicTiling`, a genuine
    nontrivial `4`-tile partition of `sierpinskiCarpetEuc` satisfying literal `IsGeomRegularPartition`
    with `(rMin, rMax, c, dSep) = (1/6, 1/2, 1/2, 1)` and pairwise disjoint interface balls.

### 2. Chromatic Tiling Theorem, Constant Dependence, and Packing Proof (`\label{thm:main_theorem}`, lines 195–232)

- **Compiled statement (`arXiv:2501.00892`)**: Theorem 4.1 asserts `χ(T) ≤ C (r_max / r_min)^{d_sep}`
  for any GRP `T` of a compact Ahlfors `d`-regular set `F ⊂ ℝ^n`, where Proposition 4.2 states that
  `C` depends only on `n`, the Ahlfors constants of `F`, and the Ahlfors constants of `S(T)`. The
  packing proof in Section 5 (`\label{sec:proof}`, line 216) claims that because relative interiors
  of tiles are disjoint, the separation-set interface balls `{B_{t'}}_{t' ∈ A_t}` around adjacent
  neighbors of a tile `t` are pairwise disjoint.
- **Note**:
  1. Disjointness of relative interiors does not imply disjointness of the interface balls `B_{t'}`
     on `S(T)` (two neighbors of `t` can share a separation-set ball, or share the same boundary
     vertex where `S(T)` is zero-dimensional).
  2. Consequently, without bounding the pointwise overlap multiplicity `M` of the interface balls
     around each tile, Theorem 4.1 and Proposition 4.2 do not hold as stated. Specifically, in `ℝ²`,
     the compact connected `m`-petal unions `petalSet m` (`m ≥ 2`) are Hausdorff Ahlfors `2`-regular
     with uniform constants `C_{1,F}, C_{2,F} > 0` independent of `m`; the partitions
     `petalTiling m` are literal GRPs with `d_sep = 0`, uniform separation-set constants
     `C_1 = 1, C_2 = 2`, `c = 1`, `r_min = 1/(8m)`, and `r_max = 2`; and the partition graph is
     `K_m` (`χ = m`), whereas `(r_max / r_min)^{d_sep} = 1`.
- **Formalized counterexamples (`Papers/arxiv_2501_00892/Errata.lean`)**:
  - `Papers.arxiv_2501_00892.erratum2_main_theorem_counterexample` (simultaneously refutes the
    unconditional uniform constant in Theorem 4.1 and Proposition 4.2).
  - `Papers.arxiv_2501_00892.erratum2_proof_disjoint_balls_false` (shows for `m = 4` that every
    valid choice of neighbor interface centers forces two distinct neighbors of a tile to have
    intersecting separation-set balls).
- **Resolution in formalization**:
  - `Papers/arxiv_2501_00892/MainTheorem.lean` proves the Chromatic Tiling Theorem assuming an
    upper bound `M` on the pointwise overlap multiplicity of the interface balls around each tile
    (`chromaticTilingTheorem_euclidean_bounded`, `chromaticTilingTheorem_of_bounded_multiplicity`),
    specializing to `M = 1` when the interface balls are pairwise disjoint
    (`chromaticTilingTheorem_euclidean_disjoint`, `chromaticTilingTheorem_of_disjoint_balls`), with
    explicit positive scaling constant `chromaticTilingConstantEuclidean n C₁S C₂S c dSep M`
    (independent of `|T|`, `r_min`, and `r_max`).
  - **Minor citation note (`\label{sec:proof}`, lines 211 and 231)**: The proof invokes the bound
    `χ(G) ≤ Δ(G) + 1` under the name of Brooks' Theorem (whereas Brooks' Theorem refines this to
    `χ(G) ≤ Δ(G)` for connected graphs that are neither complete graphs nor odd cycles, and
    `χ(G) ≤ Δ(G) + 1` is the elementary greedy/degeneracy coloring bound valid for all finite
    simple graphs, including the cliques `K_m` above). `chromaticNumber_le_add_one_of_degree_le`
    proves the general `Δ + 1` bound directly via subgraph degeneracy.

### 3. Minimal Separation Dimension Without Nontriviality (`\label{sec:discussion}`, lines 253–259)

- **Compiled statement (`arXiv:2501.00892`)**: Section 6.2 defines `d_{sep}^{min}(F)` as the
  infimum of `d_sep(T)` over all GRPs `T` of `F` and conjectures it to be a nontrivial invariant
  measuring the minimal interface complexity required to partition `F`.
- **Note**: Because the definition of partition (`\label{sec:framework}`, lines 133–135)
  does not require `|T| ≥ 2`, the singleton partition `{F}` of any compact connected Ahlfors
  `d`-regular set `F` is vacuously a GRP with `S({F}) = ∅` and `d_sep({F}) = 0`, collapsing
  `d_{sep}^{min}(F)` to `0` on every compact connected fractal (including the Sierpiński carpet).
- **Formalized counterexamples (`Papers/arxiv_2501_00892/Errata.lean`)**:
  - `Papers.arxiv_2501_00892.erratum3_minimalSeparationDim_sierpinskiCarpet_eq_zero`
  - `Papers.arxiv_2501_00892.erratum3_sierpinskiCarpet_singleton_grp`
- **Resolution in formalization**:
  - `Papers/arxiv_2501_00892/Defs.lean` defines both `minimalSeparationDim` and the two-tile
    restricted infimum `nontrivialMinimalSeparationDim`, and `CarpetCyclicGRP.lean` establishes the
    nontrivial upper bound `nontrivialMinimalSeparationDim sierpinskiCarpetEuc ≤ 1`.

## Source & Attribution

- **Title**: *The Chromatic Tiling Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions*
- **Author(s)**: Robin Jackson
- **Copyright**: Copyright © 2025 Robin Jackson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00892 (`arXiv:2501.00892v2`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, propositions, theorems, and variational
definitions in `Chromatic_Tiling_Theorem.tex`, stated on canonical
shared types (`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.IsAhlforsRegularUpTo`,
`Complex.sierpinskiCarpet`, `SimpleGraph.IsSubgraphDegenerate`, `SimpleGraph.chromaticNumber`, and
Hausdorff measure/dimension).

Three statements in the preprint require refined hypotheses as formulated in `arXiv:2501.00892`
(detailed with compiling Euclidean counterexamples in `## Formalization Notes` and
`Papers/arxiv_2501_00892/Errata.lean`):

1. **Canonical Sierpiński carpet tilings**: At level `k = 0`, the
   trivial partition `{sierpinskiCarpetEuc}` is a literal geometrically regular partition (GRP).
   For every `k ≥ 1`, `sierpinskiCarpetTiling k` satisfies Ahlfors regularity of the carpet,
   tile-partition axioms, uniform geometric regularity, and Ahlfors `1`-regularity of its
   separation set, while failing literal interface substantiality at corner-adjacent tiles; we
   prove both the repaired edge-adjacent substantiality theorem (`Nontrivial (t₁ ∩ t₂)`) and a
   literal nontrivial `4`-tile cyclic GRP (`carpetCyclicTiling`) on `sierpinskiCarpetEuc`.
2. **Chromatic Tiling Theorem & constant dependence**: Because interface balls around neighbors of
   a fixed tile can coincide on `S(T)` even in a literal GRP (`erratum2_proof_disjoint_balls_false`),
   the power-law bound requires bounding the pointwise overlap multiplicity `M` of those interface
   balls (`M = 1` in the pairwise-disjoint case) and including `c`, `d_sep`, and `M` (as well as
   the Euclidean `5^n` or metric covering factor) in the scaling constant `C`.
3. **Minimal separation dimension**: Without excluding the single-tile
   partition `{F}`, `minimalSeparationDim F = 0` for every compact connected set `F`. Both
   `minimalSeparationDim` and the nontrivial two-tile variant `nontrivialMinimalSeparationDim`
   are formalized, together with the nontrivial upper bound `nontrivialMinimalSeparationDim ≤ 1`
   on the Sierpiński carpet.

Section 1 provides motivational prose on the Sierpiński gasket, and
Section 6.1 poses an informal sharpness question without a formal theorem or conjecture statement.

## Module Map

- `Papers/arxiv_2501_00892.lean` — Top-level module re-exporting all submodules.
- `Papers/arxiv_2501_00892/AhlforsRegular.lean` — Definition 2.1 (`IsHausdorffAhlforsRegularWith`,
  `IsHausdorffAhlforsRegular`), equivalence bridges to `MeasureTheory.IsAhlforsRegularUpTo`,
  Euclidean `5^n` half-diameter covering bound, global ball-measure bounds, and zero-dimensional
  witnesses.
- `Papers/arxiv_2501_00892/Defs.lean` — Definitions 2.2–2.5 (`relInterior`, `IsTilePartition`,
  `separationSet`, `separationDim`, `IsGeomRegularPartitionWith`, `IsGeomRegularPartition`,
  `partitionGraph`, `partitionChromaticNumber`) and Section 6.2 (`minimalSeparationDim`,
  `nontrivialMinimalSeparationDim`, `isGeomRegularPartition_singleton`).
- `Papers/arxiv_2501_00892/MainTheorem.lean` — Theorem 4.1, Proposition 4.2, and Section 5 proof:
  greedy `Δ + 1` coloring via `SimpleGraph.IsSubgraphDegenerate`, explicit scaling constants
  `chromaticTilingConstant` and `chromaticTilingConstantEuclidean`, bounded-multiplicity (`M`) and
  disjoint-ball (`M = 1`) theorems on both general metric spaces and `EuclideanSpace ℝ (Fin n)`.
- `Papers/arxiv_2501_00892/SierpinskiCarpet.lean` — Isometric Euclidean Sierpiński carpet
  `sierpinskiCarpetEuc` from `Complex.sierpinskiCarpet` and proof of its Hausdorff Ahlfors
  `(Real.log 8 / Real.log 3)`-regularity.
- `Papers/arxiv_2501_00892/CarpetTiling.lean` — Canonical level-`k` `8^k`-tile partitions
  `sierpinskiCarpetTiling k`, level-`0` GRP, uniform geometric regularity, and multiplicity `≤ 4`.
- `Papers/arxiv_2501_00892/CarpetSeparation.lean` — Ahlfors `1`-regularity of
  `separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k)` (`k ≥ 1`), repaired edge-adjacent
  substantiality, and corner-adjacency counterexample (`k ≥ 1`).
- `Papers/arxiv_2501_00892/CarpetCyclicGRP.lean` — Nontrivial `4`-tile cyclic GRP
  `carpetCyclicTiling` of `sierpinskiCarpetEuc` with pairwise disjoint interface balls (`M = 1`),
  witnessing `nontrivialMinimalSeparationDim sierpinskiCarpetEuc ≤ 1` and joint non-vacuity of
  `chromaticTilingTheorem_euclidean_disjoint`.
- `Papers/arxiv_2501_00892/PetalFamily.lean` — Planar `m`-petal family (`m ≥ 2`) with uniform
  Ahlfors `2`-regularity, two-point separation set (`d_sep = 0`), and `K_m` partition graph.
- `Papers/arxiv_2501_00892/Errata.lean` — Compiling counterexamples for the three discrepancies
  in `## Formalization Notes`.

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2501_00892'
lake exe axioms --module 'Papers.arxiv_2501_00892'
```
