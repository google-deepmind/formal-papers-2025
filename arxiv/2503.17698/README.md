# Solving Tiling Enumeration Problems by Tensor Network Contractions

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai Liang, *Solving Tiling Enumeration Problems by Tensor Network
Contractions* (`arXiv:2503.17698v4`, `TilEnumbyTNC_prepv1.tex`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Kai Liang, *Solving
Tiling Enumeration Problems by Tensor Network Contractions* (`arXiv:2503.17698v4`,
`TilEnumbyTNC_prepv1.tex`, *The Electronic Journal of Combinatorics*, 2026,
DOI: https://doi.org/10.37236/14510). Every item below is local and repairable: in each case, both a
counterexample to the literal printed phrasing and the sharp amended theorem (together with all
downstream consequences) are proved under standard Lean axioms in `namespace Papers.arxiv_2503_17698`.

### 1. Incremental CRT Halting Condition (`TilEnumbyTNC_prepv1.tex:650-653`, `arXiv:2503.17698v4`)

- **Printed phrasing**: Subsection 3.1 states that during incremental Chinese Remainder Theorem
  accumulation (`R` modulo `M` updated with residue `r ≡ N (mod p)`), the accumulator `R` remains
  unchanged across prime `p` if and only if `p ∣ N`.
- **Discrepancy and repair**: When `gcd(M, p) = 1` and `p > 1`, `crtStep R M p r = R` holds if and
  only if `p ∣ (r - R)` (equivalently `p ∣ (N - R)` when `r ≡ N [ZMOD p]`), which coincides with
  `p ∣ N` only when `p ∣ R`.
  - Disproof and witnesses: `Papers.arxiv_2503_17698.not_crtStep_eq_self_iff_dvd`,
    `Papers.arxiv_2503_17698.exists_crtStep_eq_self_and_not_dvd`,
    `Papers.arxiv_2503_17698.exists_dvd_and_crtStep_ne_self`.
  - Repaired characterization and `τ`-prime deviation bound:
    `Papers.arxiv_2503_17698.crtStep_eq_self_iff_dvd_sub`,
    `Papers.arxiv_2503_17698.crtStep_eq_self_iff_dvd_target_sub`,
    `Papers.arxiv_2503_17698.prod_le_abs_sub_of_halting_misjudgment`.

### 2. Signed 32-Bit Modular Dot-Product Bound (`TilEnumbyTNC_prepv1.tex:701,710`, `arXiv:2503.17698v4`)

- **Printed phrasing**: Subsection 3.1 defines the negative-weight column-sum quantity via
  `\max_{j} \sum_{i : B_{i,j} < 0} B_{i,j}` and takes `\max` with the positive-weight column sum in
  the denominator of the signed 32-bit prime bound.
- **Discrepancy and repair**: Because negative-part column sums are nonpositive, taking `\max` over
  columns selects the least negative column sum rather than the largest magnitude; if a matrix has
  one column with zero negative entries and another with negative entries, the printed denominator
  ignores the negative column and can overflow signed 32-bit arithmetic. Replacing this by the
  maximum column magnitude of negative entries restores exact `[-2^31, 2^31 - 1]` safety.
  - Counterexamples: `Papers.arxiv_2503_17698.erratum_two_two_col_overflow`,
    `Papers.arxiv_2503_17698.exists_erratum_two_signed_overflow`.
  - Amended bound: `Papers.arxiv_2503_17698.signedPrimeBound`,
    `Papers.arxiv_2503_17698.signed_dot_mem_i32`.

### 3. Toroidal State-Tensor Size and Transpose Threshold (`TilEnumbyTNC_prepv1.tex:963,967`, `arXiv:2503.17698v4`)

- **Printed phrasing**: In Subsection 3.3, Example 3.3 (toroidal `l × h` chessboard), line 963
  writes `\theta^2 \sigma^{2h}` for the state-tensor size, and line 967 writes
  `\sigma^{2h-2} > \theta^{2l-2}` as the condition under which transposing reduces the state size.
- **Discrepancy and repair**: Cutting the width-`l` torus along a horizontal loop tracks two
  horizontal seam characters and `2l` vertical frontier characters, giving state-tensor size
  `\theta^2 \sigma^{2l}` before transposition and `\sigma^2 \theta^{2h}` after transposition;
  transposing reduces the state size precisely when `\theta^{2h-2} < \sigma^{2l-2}`.
  - Counterexamples: `Papers.arxiv_2503_17698.torus_frontier_card_counterexample`,
    `Papers.arxiv_2503_17698.torus_transpose_shrink_counterexample`,
    `Papers.arxiv_2503_17698.torus_transpose_inflate_counterexample`.
  - Amended formulas: `Papers.arxiv_2503_17698.card_torusSeamFrontier`,
    `Papers.arxiv_2503_17698.torus_transpose_lt_iff`.

### 4. Unbounded I-Polyomino Tile Set (`TilEnumbyTNC_prepv1.tex:1007-1008`, `arXiv:2503.17698v4`)

- **Printed phrasing**: Subsection 4.1, Example 4.1 lists 5 Wang tiles over `\{\sharp, 1\}` for
  tiling by all I-shaped polyominoes `\{I_1, I_2, I_3, \ldots\}`.
- **Discrepancy and repair**: The 5 printed tiles omit the internal continuation tiles
  `\langle 1, \sharp, \sharp, 1\rangle` and `\langle \sharp, 1, 1, \sharp\rangle`, so they decompose
  `\{I_1, I_2\}` rather than `iOminoSet` (yielding `3` instead of `4` tilings on a `1 × 3` board).
  Restoring the two continuation tiles yields a 7-tile Wang decomposition of `iOminoSet` matching
  Table 1 and the `1431655765` prime bound.
  - Disproof and `1 × 3` witness: `Papers.arxiv_2503_17698.isWangDecomposition_iOminoPrinted5`,
    `Papers.arxiv_2503_17698.not_isWangDecomposition_iOminoPrinted5_iOminoSet`,
    `Papers.arxiv_2503_17698.regionWangSum_iOminoPrinted5_1x3_ne_polyominoTilingCount`.
  - Repaired 7-tile decomposition: `Papers.arxiv_2503_17698.isWangDecomposition_iOminoAllTiles`.

### 5. Square-Tetromino `O_4` Closure Hypothesis (`TilEnumbyTNC_prepv1.tex:1324-1338`, `arXiv:2503.17698v4`)

- **Printed phrasing**: Proposition 4.3 states that if `T` is a Wang decomposition of
  `M` containing `\langle \sharp, 1, \sharp, \sharp\rangle` with `2, 2' \notin \Theta`, then
  adjoining `\langle \sharp, 1, \sharp, 2\rangle, \langle 2, 1, \sharp, \sharp\rangle` (or the two
  bottom-`1` tiles `\langle \sharp, \sharp, 1, 2'\rangle, \langle 2', \sharp, 1, \sharp\rangle` in
  the proof) yields a Wang decomposition of `M \cup \{O_4\}`.
- **Discrepancy and repair**: If `T` contains any other tile with `top = 1` (such as
  `\langle \sharp, 1, 2, \sharp\rangle` in the `\{I_2, I_3\}` decomposition) or if `O_4` is already
  rotationally congruent to a member of `M`, the adjoined `2'` tiles can glue onto non-root `top = 1`
  edges to form larger hybrid polyominoes (for example, a `2 × 3` hexomino) or duplicate `O_4`
  tilings. Requiring `\langle \sharp, 1, \sharp, \sharp\rangle` to be the unique tile in `T` with
  `top = 1` and `O_4` not rotationally congruent to any shape in `M` makes the construction valid
  for all relevant subsets of `\{I_1, I_2, I_3, L_3, O_4\}`.
  - Counterexamples: `Papers.arxiv_2503_17698.not_isWangDecomposition_erratum4Tiles'`,
    `Papers.arxiv_2503_17698.regionWangSum_erratum4Tiles'_ne_polyominoTilingCount`.
  - Repaired closures: `Papers.arxiv_2503_17698.isWangDecomposition_insert_squareO4`,
    `Papers.arxiv_2503_17698.isWeightedWangDecomposition_insert_squareO4`.

### 6. Merged Horizontal Label Remark for `{I_2, L_3, O_4}` (`TilEnumbyTNC_prepv1.tex:1391-1402`, `arXiv:2503.17698v4`)

- **Printed phrasing**: Following Example 4.7, a remark suggests that merging the horizontal
  labels `{}_{\triangleleft}1` and `1_{\triangleright}` in the `{I_2, L_3}` tile set (together with
  `\langle \sharp, 2, \sharp, 1\rangle` and `\langle 1, 2, \sharp, \sharp\rangle` for `O_4`) gives a
  smaller valid decomposition of `\{I_2, L_3, O_4\}`.
- **Discrepancy and repair**: Identifying `{}_{\triangleleft}1` and `1_{\triangleright}` allows
  `\langle \sharp, \sharp, 1, 1_{\triangleright}\rangle` and `\langle {}_{\triangleleft}1, 2, \sharp, \sharp\rangle`
  to bond horizontally into a Z-tetromino `tetZ`, overcounting `{I_2, L_3, O_4}` tilings on `3 × 4`.
  Keeping `{}_{\triangleleft}1` and `1_{\triangleright}` distinct yields exact decompositions.
  - Disproof and witnesses: `Papers.arxiv_2503_17698.not_isWangDecomposition_i2l3MergedTiles`,
    `Papers.arxiv_2503_17698.regionWangSum_i2l3MergedTiles_tetZ_ne`,
    `Papers.arxiv_2503_17698.regionWangSum_i2l3MergedTiles_3x4_ne`.
  - Unmerged decomposition: `Papers.arxiv_2503_17698.isWangDecomposition_i2l3Tiles`,
    `Papers.arxiv_2503_17698.exists_wangDecomp_of_mem_smallFiveSubsets`.

### 7. Tetromino Signed `ℤ`-Wang Tile List (`TilEnumbyTNC_prepv1.tex:1548-1559`, `arXiv:2503.17698v4`)

- **Printed phrasing**: Subsection 4.3 displays a 20-tile signed `ℤ`-Wang tile sum for all 7
  one-sided tetrominoes.
- **Discrepancy and repair**: Relative to the tree-growing rules earlier in Subsection 4.3, the
  displayed sum omits the horizontal `3_{\triangleright}` root and branch tiles
  (`\langle \sharp, \sharp, \sharp, 3_{\triangleright}\rangle`,
  `\langle 3_{\triangleright}, \sharp, 2, \sharp\rangle`,
  `\langle 3_{\triangleright}, \sharp, \sharp, 2_{\triangleright}\rangle`,
  `\langle 3_{\triangleright}, \sharp, 1, 1_{\triangleright}\rangle`) and
  `\langle 2_{\triangleright}', \sharp, \sharp, 1_{\triangleright}\rangle`, and prints
  `\langle \sharp, 2, 1_{\triangleright}, \sharp\rangle` in place of
  `\langle \sharp, 2, \sharp, 1_{\triangleright}\rangle` (evaluating `tetO` to `-1` and horizontal
  `horizTetI` to `0`). Restoring these tiles gives a 25-tile signed `ℤ`-Wang decomposition over
  `\sigma = 4, \theta = 7`.
  - Disproof and witnesses: `Papers.arxiv_2503_17698.not_isWeightedWangDecomposition_tetWangPrintedSet`,
    `Papers.arxiv_2503_17698.irreducibleWangSum_tetWangPrintedSet_tetO`,
    `Papers.arxiv_2503_17698.irreducibleWangSum_tetWangPrintedSet_horizTetI`.
  - Repaired decomposition: `Papers.arxiv_2503_17698.tetWangSet_isWeightedWangDecomposition`,
    `Papers.arxiv_2503_17698.regionWangSum_tetWangSet`.

### 8. Pentomino Signed `ℤ`-Wang Tile List (`TilEnumbyTNC_prepv1.tex:1712-1721`, `arXiv:2503.17698v4`)

- **Printed phrasing**: Subsection 4.4 displays a 50-tile signed `ℤ`-Wang tile sum for all 18
  one-sided pentominoes.
- **Discrepancy and repair**: Line 1717 prints `\langle 3_{\triangleright}', \sharp, \sharp, 2\rangle`
  in place of `\langle 3_{\triangleright}', \sharp, \sharp, 2_{\triangleright}\rangle`, and line 1720
  swaps the horizontal sink labels `\langle {}_{\triangleleft}1, \sharp, \sharp, \sharp\rangle` and
  `\langle \sharp, \sharp, \sharp, 1_{\triangleright}\rangle` (evaluating `pentI` and `pentP` to `0`
  and `pentP'` and `pentPRot2` to `-1`). Correcting those three tiles yields a 50-tile signed
  `ℤ`-Wang decomposition over `\sigma = 5, \theta = 12`.
  - Disproof and witnesses:
    `Papers.arxiv_2503_17698.not_isWeightedWangDecomposition_pentWangPrintedSet`,
    `Papers.arxiv_2503_17698.irreducibleWangSum_pentWangPrintedSet_pentI`,
    `Papers.arxiv_2503_17698.irreducibleWangSum_pentWangPrintedSet_pentP`,
    `Papers.arxiv_2503_17698.irreducibleWangSum_pentWangPrintedSet_pentP'`,
    `Papers.arxiv_2503_17698.irreducibleWangSum_pentWangPrintedSet_pentPRot2`.
  - Repaired decomposition: `Papers.arxiv_2503_17698.pentWangSet_isWeightedWangDecomposition`,
    `Papers.arxiv_2503_17698.regionWangSum_pentWangSet`.

### 9. Even-Width Symmetry-Axis Folded Tile Sum (`TilEnumbyTNC_prepv1.tex:2044`, `arXiv:2503.17698v4`)

- **Printed phrasing**: In Subsection 5.2, Example 5.2 (left-right symmetric placements of
  `\{I_2, I_3\}`), applying the rightmost-column substitution of lines 2036–2040 (`\beta = \alpha'`)
  to the 10-tile folded interior set of lines 2027–2028 is written on line 2044 as an unweighted sum
  of 7 distinct tiles including `1 \cdot \langle \sharp, \sharp, \sharp, \sharp\rangle`.
- **Discrepancy and repair**: Both `\langle \sharp, \sharp, \sharp, 11\rangle` (`\beta = \alpha' = 1`,
  representing a horizontal domino straddling the symmetry axis) and
  `\langle \sharp, \sharp, \sharp, \sharp\rangle` (`\beta = \alpha' = 0`, representing two symmetric
  monominoes) satisfy `\beta = \alpha'` and project to `\langle \sharp, \sharp, \sharp, \sharp\rangle`,
  giving it weight `2` in the `K`-Wang tile sum; weight `1` undercounts `2 × 1` (`1 ≠ 2`) and `4 × 1`
  (`2 ≠ 3`). In addition, line 1974 of Example 5.1 contains a minor notation slip writing `\mu - 1`
  for `\nu - 1` in the modulo-`\nu` counter wrap-around term, which is formalized directly with
  `\nu` in `Papers.arxiv_2503_17698.countModTileSet`.
  - Counterexamples: `Papers.arxiv_2503_17698.erratum_eight_printed_ne_lrSymCount_2x1`,
    `Papers.arxiv_2503_17698.erratum_eight_printed_ne_lrSymCount_4x1`.
  - Repaired enumeration and contraction:
    `Papers.arxiv_2503_17698.lrFoldEvenAxisRepairedSet`,
    `Papers.arxiv_2503_17698.regionWangSumPos_lrFoldEven_eq`,
    `Papers.arxiv_2503_17698.helicoidFold_lrFoldEven_eq`.

## Source & Attribution

- **Title**: *Solving Tiling Enumeration Problems by Tensor Network Contractions*
- **Author(s)**: Kai Liang
- **Copyright**: Copyright © 2026 Kai Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17698 (`arXiv:2503.17698v4`), published in *The Electronic Journal of Combinatorics* (2026), DOI: https://doi.org/10.37236/14510
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, constructions, propositions, worked examples, complexity formulas, and
amended statements across Sections 1–5 are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on planar lattice polyomino foundations in
`PaperLib.Combinatorics.Grid.Polyomino`:

- **Sections 2–3 (Tensor contractions, helicoids, modular CRT, and chessboard shapes)**:
  co-lexicographic and C-style row-major tensor indexing, index rotation, matrix flattening and
  contraction, `K`-Wang tiles, helicoid frontier states and `b*`-sliced matrix multiplication,
  `ZMod p` homomorphic projection, incremental Chinese Remainder Theorem recovery, 32-bit unsigned
  and signed modular overflow bounds, rectangular chessboards with simultaneous row-layer extraction
  and transpose symmetry, irregular regions via `♭`-tile padding (including the 3rd-order 3-pillow
  and 17-cell snake regions), vertical and horizontal cylinders (Methods 1 and 2 and their state
  threshold), and `l × h` toroidal tilings.
- **Section 4 (Polyomino congruence, Wang decompositions, small polyominoes, tetrominoes, and
  pentominoes)**: rotational congruence, glue-graph connected-component partitions, weighted and
  unweighted Wang decompositions, bounded-area existence (Proposition 4.1), monomino `I_1` and
  square-tetromino `O_4` closures (Propositions 4.2 and 4.3), unbounded I-polyominoes and the
  growing method, decompositions for all 31 nonempty subsets of `{I_1, I_2, I_3, L_3, O_4}`,
  classification of all 7 one-sided tetrominoes (19 fixed orientations) and all 18 one-sided
  pentominoes (63 fixed orientations), and signed `ℤ`-Wang decompositions of both families.
- **Section 5 (Generalizations, restricted tilings, and symmetry folding)**: triangular (polyiamond)
  and hexagonal (polyhex) helicoid tensor contractions, partial placements and the monomino-filling
  bijection, exact-count and modulo-`ν` counter helicoid contractions, even- and odd-width
  left-right symmetric chessboard folding, exponential state-tensor size reduction, position-dependent
  transposed vertical folding, Burnside/Pólya flip-equivalence enumeration, and the `{I_2, O_4}`
  odd-area obstruction noted in Subsection 5.3.

Empirical single-core CPU timing tables in Subsection 4.5 and large-width numerical entries in
Tables 1 and 3 are benchmark reports, while Problems 5.1–5.5 in Subsection 5.3 are open research
problems posed by the author. Nine local statement discrepancies in `arXiv:2503.17698v4` are
documented alongside both counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2503_17698.lean` | Root umbrella re-exporting all 17 submodules |
| `Papers/arxiv_2503_17698/LatticeSeams.lean` | Generic step and lag seam predicates (`IsStepSeam`, `IsLagSeam`) for helicoid lattices |
| `Papers/arxiv_2503_17698/ModularCrt.lean` | Co-lexicographic/lexicographic tensor indexing, rotation, flattening, contraction, incremental CRT, halting repair, and 32-bit unsigned/signed modular bounds |
| `Papers/arxiv_2503_17698/WangHelicoid.lean` | `WangTile`, `WangTileSet`, helicoid frontier states, `helicoidStep`, `helicoidFold`, sliced matrix product, and `ZMod p` invariance |
| `Papers/arxiv_2503_17698/RectWang.lean` | Rectangular chessboards (`rectRegion`), `RegionWangTiling`, `rectLayerStep`, transpose symmetry, frontier size `θ σ^l`, and domino benchmarks |
| `Papers/arxiv_2503_17698/RegionShapes.lean` | Irregular regions (`blankTileSet`, 3-pillow, snake), vertical and horizontal cylinders (Methods 1 & 2), and `l × h` torus tilings and frontier repairs |
| `Papers/arxiv_2503_17698/PolyominoShapes.lean` | Rotational congruence on `ℤ × ℤ`, `PolyominoTiling`, I-polyominoes, `{I_1, I_2, I_3, L_3, O_4}` (31 subsets), `O_4` enumeration, and area obstructions |
| `Papers/arxiv_2503_17698/TetroPentomino.lean` | Non-cut cell removal and complete classification of all 7 one-sided tetrominoes and all 18 one-sided pentominoes |
| `Papers/arxiv_2503_17698/PolyominoDecomp.lean` | `glueGraph`, `wangTilingFinpartition`, `IrreducibleWangTiling`, `IsWangDecomposition`, `IsWeightedWangDecomposition`, and the master region enumeration theorem |
| `Papers/arxiv_2503_17698/DecompClosures.lean` | Bounded-area existence (Prop. 4.1), monomino `I_1` closure (Prop. 4.2), and repaired `O_4` closure (Prop. 4.3) |
| `Papers/arxiv_2503_17698/IOminoExamples.lean` | Example 4.1 (`iOminoSet` 7-tile repair vs. 5-tile `{I_1, I_2}` set), width-1 formula `2^(h-1)`, Table 1 small entries, growing method, and `{I_2, I_3}` subsets |
| `Papers/arxiv_2503_17698/SmallPolyExamples.lean` | Explicit Wang decompositions for `O_4`, `I_2+O_4`, `I_2+L_3` (plus merged-label counterexample), `L_3`, `I_2+I_3+L_3`, `I_3+L_3`, and all 31 nonempty subsets |
| `Papers/arxiv_2503_17698/SignedDecomp.lean` | Signed `ℤ`-Wang decompositions of all 7 one-sided tetrominoes (`σ = 4, θ = 7`) and all 18 one-sided pentominoes (`σ = 5, θ = 12`), plus printed-sum counterexamples |
| `Papers/arxiv_2503_17698/TriLattice.lean` | Triangular lattice (polyiamond) helicoid states, up/down step pairs, sliced matrix products, and `ZMod p` invariance |
| `Papers/arxiv_2503_17698/HexLattice.lean` | Hexagonal lattice (polyhex) 6-edge tiles, lag-`2l` helicoid contractions, sliced matrix products, and `ZMod p` invariance |
| `Papers/arxiv_2503_17698/RestrictedTilings.lean` | Partial placements, monomino-filling bijection, and Example 5.1 exact-count and modulo-`ν` counter helicoids |
| `Papers/arxiv_2503_17698/SymmetricTilings.lean` | Left-right reflection involutions, symmetric placements/tilings, folded alphabets `FoldH`/`FoldV`, and 10-tile symmetric pair characterization |
| `Papers/arxiv_2503_17698/SymmetricFolding.lean` | Even- and odd-width folded contractions (plus line-2044 axis multiplicity repair), complexity reduction, transposed vertical folding, and Burnside/Pólya flip quotients |
