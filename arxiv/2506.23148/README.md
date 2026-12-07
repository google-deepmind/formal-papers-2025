# Formalization of `arXiv:2506.23148`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Joint equidistributions of mesh patterns 123 and 132 with minus antipodal shadings*
- **Author(s)**: Shuzhen Lv, Philip B. Zhang
- **Copyright**: Copyright © 2025 Shuzhen Lv, Philip B. Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23148 (`arXiv:2506.23148v3`); arXiv math.CO (2025); source TeX file `mesh_pattern_123_132-antipodal-r2.tex` (2025-12-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes **all 112 proved minus antipodal `(123, 132)` mesh-pattern joint
equidistributions** (`X^(1)_{1..22}`, `Y^(1)_{1..22}`, `X^(2)_{1..17}`, `Y^(2)_{1..17}`,
`X^(3)_{1..9}`, `Y^(3)_{1..9}`, `X^(4)_{1..6}`, `Y^(4)_{1..6}`, and Pairs 113–116), all intermediate
bijections, recurrences, Stirling-number closed forms, and pair Wilf-equivalences of Sections 2–6,
as well as **all 562 listed (558 distinct) extended non-minus-antipodal shadings in Table 12** (plus
the four omitted corner-free pairs `shadingX2NoCorner 3, 4` and `shadingY2NoCorner 3, 4`), with
zero `sorry`s.

The 14 unproved **Section 7 Conjectures 1–4** (`X^(4)_{7,8}`, `Y^(4)_{7,8}`, and Pairs 117–126) are
defined as explicit open-conjecture `Prop` predicates (`LvZhangTypeFourSevenConjecture`,
`LvZhangTypeFourEightConjecture`, `LvZhangPairs117And118Conjecture`, `LvZhangPairs119To126Conjecture`)
in `Papers.arxiv_2506_23148.MeshBridge`. In `OtherShadings.lean`, we prove their unconditional
minus-antipodality and inverse-transpose relations and provide conditional bridge theorems
parameterized by those conjecture `Prop` hypotheses.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2506_23148.LvZhangTypeFourSevenConjecture`,
  `Papers.arxiv_2506_23148.LvZhangTypeFourEightConjecture`,
  `Papers.arxiv_2506_23148.LvZhangPairs117And118Conjecture`, and
  `Papers.arxiv_2506_23148.LvZhangPairs119To126Conjecture` (Section 7 Conjectures 1–4 of
  `arXiv:2506.23148`, passed explicitly as `Prop` hypotheses to `conjecture_X4_Y4_seven`,
  `conjecture_X4_Y4_eight`, `conjecture_pairs_117_118`, and `conjecture_pairs_119_to_126`).

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2506_23148`, built on the canonical
`PaperLib.Combinatorics.PermutationPattern` carriers (`Combinatorics.MeshPattern`, `PatternPerm`,
`Equiv.Perm` record statistics) and `Mathlib.Combinatorics.Enumerative.Stirling`:

- [`Papers/arxiv_2506_23148.lean`](Papers/arxiv_2506_23148/): Root umbrella re-exporting all 17 paper modules.
- [`MeshBridge.lean`](Papers/arxiv_2506_23148/MeshBridge.lean): Paper-local bridge onto canonical `Combinatorics.MeshPattern`, `Equiv.Perm.meshCount`, `jointMeshCount`, `IsJointEquidistributed`, `SameJointDist`, `IsMinusAntipodalShading`, `ℕ`-valued `jointDistPoly`, Stirling Chu–Vandermonde convolution and record-Stirling enumeration (`card_filter_rmax_eq`, `card_filter_rmin_eq`), and the four Section 7 conjecture `Prop` predicates.
- [`Defs.lean`](Papers/arxiv_2506_23148/Defs.lean): Border bases (`baseX1`..`baseY4`, `baseX2NoCorner`, `baseY2NoCorner`), `liftShading`, `pat12`/`pat21`/`pat123`/`pat132`, generating polynomials `polyT`/`polyH`, dihedral symmetries (`horizFlip2`, `vertFlip2`, `IsHorizSymm2`, `IsVertSymm2`), and all inner/full shading tables.
- [`UniqueSwap.lean`](Papers/arxiv_2506_23148/UniqueSwap.lean): Coordinate-level occurrence predicates (`IsOcc12`, `IsOcc21`, `IsOcc123`, `IsOcc132`), transpose involution `π ↦ π * swap u v`, and general at-most-one-occurrence joint-equidistribution criterion.
- [`TypeOneSymmetry.lean`](Papers/arxiv_2506_23148/TypeOneSymmetry.lean): Section 2 first-entry block decomposition (`firstSplitSigmaEquiv`), **Lemma 2.1** (`reduction_lemma`), **Subsection 2.1 / Table 2** (`X^(1)_{1..16}`, `Y^(1)_{1..16}`), and **Theorem 2.7** (`X^(1)_{19..22}`, `Y^(1)_{19..22}`, Table 3).
- [`TypeOneStirling.lean`](Papers/arxiv_2506_23148/TypeOneStirling.lean): Largest-element insertion on `Equiv.Perm`, **Theorem 2.2** (Kitaev–Liese box pattern), **Theorem 2.3** (`X^(1)_{17,18}`, `Y^(1)_{17,18}`), and **Lemma 2.5** (unsigned Stirling first-kind formulas for `H_{n,k,ℓ}` and `H_n(x,y)`).
- [`TypeOneWilf.lean`](Papers/arxiv_2506_23148/TypeOneWilf.lean): **Theorem 2.4** (`X^(1)_{9..18}`, `Y^(1)_{9..18}`, repaired Eqs. `(1)`–`(2)` for `n ≥ 2` + `n = 1` / `n = 3` counterexamples) and **Corollary 2.6** (pair Wilf-equivalence across `{X^(1)_{1..18}, Y^(1)_{1..18}}`).
- [`TypeTwoBlocks.lean`](Papers/arxiv_2506_23148/TypeTwoBlocks.lean): Section 3 left-to-right-minima block decomposition `blockA π m`, fiber invariance, hybrid telescoping, and standardization uniformly for `baseX2NoCorner ⊆ B ⊆ baseX2`.
- [`TypeTwoPeeling.lean`](Papers/arxiv_2506_23148/TypeTwoPeeling.lean): Block multi-occurrence engines for **Theorems 3.3–3.4** (`X^(2)_{11,12}`, + multi-occurrence counterexample in `S₄`/`S₅`) and **Lemma 3.5 / Theorem 3.6** (last-index peeling bijection `boxInvol` for `X^(2)_{13}`).
- [`TypeTwo.lean`](Papers/arxiv_2506_23148/TypeTwo.lean): Complete Section 3 formalization: **Subsection 3.1 / Table 4** (`X^(2)_{1..8}`, `Y^(2)_{1..8}`, + `Y^(2)_5` printed-coordinate refutation), **Theorems 3.1–3.2, 3.7–3.10**, and **Section 3 Remark** (`shadingX2NoCorner 1..17`, `shadingY2NoCorner 1..17`).
- [`TypeThree.lean`](Papers/arxiv_2506_23148/TypeThree.lean): Section 4 formalization: **Subsection 4.1 / Table 6** (`X^(3)_{1..8}`, `Y^(3)_{1..8}` via open-interval reversal between consecutive LTR minima) and **Subsection 4.2 / Theorem 4.1 / Table 7** (`X^(3)_9`, `Y^(3)_9`).
- [`TypeFourSwap.lean`](Papers/arxiv_2506_23148/TypeFourSwap.lean): Section 5.1 (**Theorems 5.1, 5.2, 5.3, 5.5**, Table 8) single-occurrence swap proofs for `X^(4)_{1,2,3,5}` and `Y^(4)_{1,2,3,5}`, plus `S₆` multi-occurrence witness for `X^(4)_4`.
- [`TypeFourSuffix.lean`](Papers/arxiv_2506_23148/TypeFourSuffix.lean): Inductive `(P, Q, R)` generating-polynomial symmetry engine for adjacent suffix-extremal ascents and descents (`adjCounts_symm`).
- [`TypeFour.lean`](Papers/arxiv_2506_23148/TypeFour.lean): **Theorem 5.4** (`X^(4)_4`, `Y^(4)_4`) proved via prefix-fiber localization at `π⁻¹(0)` and `TypeFourSuffix`.
- [`TypeFourSix.lean`](Papers/arxiv_2506_23148/TypeFourSix.lean): **Section 5.2 / Theorem 5.6 / Table 9** (`X^(4)_6`, `Y^(4)_6`): Eqs. `(6)`–`(9)` recurrence over `ℤ[x, y]` matching `X^(1)_9` (`{X^(1)_{9..18}, Y^(1)_{9..18}}`).
- [`OtherShadings.lean`](Papers/arxiv_2506_23148/OtherShadings.lean): **Section 6 / Table 10** (Pairs 113–116), `n = 4` counterexample to the Section 7 Pairs 113–116 distribution remark (`n ≤ 3` coincidence and `n ≤ 4` avoidance coincidence), and **Section 7 / Table 11** unconditional transpose proofs + conditional Conjectures 1–4 bridges.
- [`SummaryShadings.lean`](Papers/arxiv_2506_23148/SummaryShadings.lean): Paper-wide summary of all `112` proved and `14` conjectured minus antipodal shadings (`126` total) and algebraic `64 + 64 - 16 = 112` characterization of `horizSymm2Shadings ∪ vertSymm2Shadings`.
- [`ExtendedShadings.lean`](Papers/arxiv_2506_23148/ExtendedShadings.lean): Complete **Table 12** formalization (`562` listed, `558` distinct non-minus-antipodal non-symmetric shadings, Row 1 duplicates, exact row characterizations, joint equidistribution, disjointness from the `112` proved shadings, and the `4` omitted corner-free pairs).

## Formalization Notes

Recorded against `mesh_pattern_123_132-antipodal-r2.tex`
(`arXiv:2506.23148`):

1. **Theorem 2.4 (`mesh_pattern_123_132-antipodal-r2.tex:502-517`, Equations `(1)` and `(2)`)**:
   - *Boundary hypothesis `n ≥ 2`*: Theorem 2.4 states Equations `(1)` and `(2)` without restricting
     `n ≥ 2`. At `n = 1` and `k = ℓ = 0`, the `(0, 0)` branch evaluates to `2 (1 - 1)! = 2`, whereas
     `T_{1, 0, 0} = 1` (there is a single permutation of length `1`, avoiding both length-3
     patterns). Proved in
     `Papers.arxiv_2506_23148.cardT_one_shadingX1_nine_ne_two_mul_factorial` (`TypeOneWilf.lean`).
   - *Boundary terms `k = 0` and `ℓ = 0` in Eq. `(2)` (`mesh_pattern_123_132-antipodal-r2.tex:515`)*:
     Equation `(2)` sums over `1 ≤ k ≤ n - 1` and `1 ≤ ℓ ≤ n - 1` plus `2(n - 1)!`, omitting the
     boundary terms with `k > 0, ℓ = 0` and `k = 0, ℓ > 0`. At `n = 3`, the identity permutation
     `123` contributes `1` to `T_{3, 1, 0}`, whereas the literal `1 ≤ k, 1 ≤ ℓ` polynomial has
     coefficient `0` at `x¹ y⁰`. Proved in
     `Papers.arxiv_2506_23148.polyT_three_shadingX1_nine_ne_printed_eq2` (`TypeOneWilf.lean`).
   - *Repaired formalization*: `cardT_shadingX1_nine_to_eighteen_zero_zero`,
     `cardT_shadingX1_nine_to_eighteen_nat`, `cardT_shadingX1_nine_to_eighteen_rat`,
     `cardT_shadingX1_nine_to_eighteen`, `polyT_shadingX1_nine_to_eighteen_nat`, and
     `polyT_shadingX1_nine_to_eighteen` (`TypeOneWilf.lean`) establish both identities for `n ≥ 2`,
     summing `(k, ℓ) ∈ [0, n - 1]²` excluding `(0, 0)` alongside `2(n - 1)!`.

2. **Table 4 (`mesh_pattern_123_132-antipodal-r2.tex:743`, entry `Y^(2)_5`)**:
   - *Printed coordinate `(3, 3)` vs. `(3, 1)`*: Table 4 prints the shading of `Y^(2)_5` as
     `{(0,0), (1,0), (1,1), (1,2), (2,0), (0,3), (3,2), (3,3)}` (`shadingY2FivePrinted`), whereas
     the inverse transpose `(X^(2)_5)^i` is
     `{(0,0), (1,0), (1,1), (1,2), (2,0), (0,3), (3,1), (3,2)}` (`shadingY2 5`). On `S₄`, the
     printed shading is neither minus antipodal nor jointly equidistributed
     (`cardT 4 shadingY2FivePrinted 1 0 = 6 ≠ 3 = cardT 4 shadingY2FivePrinted 0 1`). Proved in
     `Papers.arxiv_2506_23148.cardT_four_shadingY2FivePrinted` and
     `Papers.arxiv_2506_23148.shadingY2FivePrinted_erratum` (`TypeTwo.lean`).
   - *Repaired formalization*: `shadingY2 5` (defined as the lifted transpose of `innerX2 5`)
     satisfies joint equidistribution (`isJointlyEquidistributed_shadingY2`).

3. **Single-occurrence proof remarks in Section 3.2 (`mesh_pattern_123_132-antipodal-r2.tex:843,850`, Theorems 3.3–3.4) and Section 5.1 (`mesh_pattern_123_132-antipodal-r2.tex:1349-1361`, Theorem 5.4)**:
   - *Theorems 3.3–3.4*: The informal proof notes that each left-to-right minimum block `A_i`
     contains at most one occurrence of `p_1` and one of `p_2`, whereas `σ = 3124 ∈ S₄` contains `2`
     occurrences of `(12, innerX2 11)` and `π = 14235 ∈ S₅` contains `2` occurrences of
     `(123, shadingX2 11)` inside `A_0` (`innerX2_eleven_block_multi_occ_witness` in
     `TypeTwoPeeling.lean`). Both theorems hold and are proved via the multi-occurrence involution
     `σ ↦ σ⁻¹ * Fin.revPerm`.
   - *Theorem 5.4 and Theorems 5.4–5.5 headings*: Lines 1349–1350 remark that `X^(4)_i` (`3 ≤ i ≤ 5`)
     admits at most one occurrence per permutation, whereas in `S₆`, `312645` contains `2`
     occurrences of `(123, shadingX4 4)` and `316254` contains `2` occurrences of
     `(132, shadingX4 4)` (`shadingX4_four_multi_occ_witness_fin6` in `TypeFourSwap.lean`). Theorem
     5.4 holds and is proved via prefix-fiber localization at `π⁻¹(0)` in `TypeFour.lean`.
     Additionally, the headings on lines 1355 and 1359 print `Pairs X^(4)_4 and X^(4)_4` and
     `Pairs X^(4)_5 and X^(4)_5` while the statements themselves cover both `X^(4)_j` and `Y^(4)_j`.

4. **Section 7 remark comparing Pairs 113–116 with `{X^(1)_i}_{i=9}^{18}` and `{Y^(1)_i}_{i=9}^{18}` (`mesh_pattern_123_132-antipodal-r2.tex:1472`)**:
   - Line 1472 notes that computer experiments suggest Pairs 113–116 share the joint distribution of
     `{X^(1)_i}_{i=9}^{18}` and `{Y^(1)_i}_{i=9}^{18}`. While all `n ≤ 3` bivariate counts
     (`cardT_le_three_coincidence_pairs113_to_116`) and all `n ≤ 4` simultaneous-avoidance counts
     `k = ℓ = 0` (`cardT_four_avoidance_coincidence_pairs113_to_116`) coincide, every Pair 113–116
     has at most one occurrence per permutation (`cardT 4 R 2 0 = 0`), whereas `1234 ∈ S₄` has `2`
     occurrences of `(123, shadingX1 9)` and
     `cardT 4 (shadingX1 j) 2 0 = cardT 4 (shadingY1 j) 2 0 = 1` for `9 ≤ j ≤ 18`. Proved in
     `Papers.arxiv_2506_23148.shadingX1_nine_two_occ_witness_fin4` and
     `Papers.arxiv_2506_23148.not_sameJointDistribution_pairs113_to_116_shadingX1_Y1_nine_to_eighteen`
     (`OtherShadings.lean`).

5. **Section 7 (`mesh_pattern_123_132-antipodal-r2.tex:1531`) and Table 12 (`mesh_pattern_123_132-antipodal-r2.tex:1533-1998`)**:
   - *Duplicate entries in Row 1 (`562` listed vs. `558` distinct)*: Row 1 lists `98` inner `2 × 2`
     shadings, repeating `{(0, 1), (2, 1)}` (at 0-based positions `5` and `62`) and
     `{(1, 0), (1, 2)}` (at positions `8` and `59`), giving `96` distinct inner shadings and `558`
     distinct `3 × 3` shadings (`extendedListedShadings_length`, `extendedRow1Raw_duplicates`,
     `extendedShadings_card` in `ExtendedShadings.lean`).
   - *Row 4–5 provenance and four omitted corner-free pairs*: Line 1531 remarks that Table 12
     results follow from Subsections 2.1, 3.1, or 4.1; Rows 4–5 also include the `18` non-symmetric
     corner-free pairs `shadingX2NoCorner j` and `shadingY2NoCorner j` (`9 ≤ j ≤ 17`) from
     Subsection 3.2 and omit the four valid non-minus-antipodal, non-symmetric, jointly
     equidistributed corner-free pairs `shadingX2NoCorner 3, 4` and `shadingY2NoCorner 3, 4`
     (`innerX2_nine_to_seventeen_not_horizSymm2`, `omittedCornerFreeShadings_properties` in
     `ExtendedShadings.lean`).
