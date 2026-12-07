# Formalization of `arxiv-2505.02336`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Derong Kong, Beibei Sun, and Zhiqiang Wang, *Open dynamical systems with a moving
hole* (`Revision-Kong-Sun-Wang-2025.tex`).

**Umbrella target**: `Papers.arxiv_2505_02336` (`Papers/arxiv_2505_02336.lean`), re-exporting all
17 leaf modules under `Papers/arxiv_2505_02336/`.

**Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, zero custom
axioms, zero `megatheorem`s, zero proxy `*Data`/`IsValid*` structures.

## Formalization Notes

No genuine mathematical differences from the source text requiring statement repairs or counterexamples were found in
`Revision-Kong-Sun-Wang-2025.tex` (Derong Kong, Beibei Sun, and
Zhiqiang Wang, *Open dynamical systems with a moving hole*).

### Proof-Level Clarifications (Statements Faithful)

1. **Ratio-cone invariance for `poMatrix` (`\label{lem:bound-A-B}`, lines 883–910)**:
   In the proof of Lemma `\label{lem:bound-A-B}`, the text states that the normalized ratio cone
   `V = {v ∈ ℝ^m_{≥0} : ∑ v_i = 1, (b - 1) v_i ≤ v_{i+1} ≤ b v_i}` (`simplexCone b m`) yields
   two-sided `ℓ¹` matrix-power bounds `C₁⁻¹ λ^n ≤ ‖v A^n‖₁ ≤ C₁ λ^n`. As formalized in
   `Papers/arxiv_2505_02336/MatrixCones.lean`, for `b = 3` and `m = 3` the vector
   `v = (1/7, 2/7, 4/7) ∈ simplexCone 3 3` maps under `poMatrix 3 3` to `(2/7, 4/7, 2)`, which
   fails the upper ratio inequality `w 2 ≤ 3 * w 1`
   (`MovingHole.not_mem_ratioCone_vecMul_poMatrix_three_three`). Using the invariant lower-ratio
   subcone `MovingHole.lowerRatioCone b m` (`(b - 1) v_i ≤ v_{i+1}` with `v_i > 0`) together with
   an explicit positive right Perron eigenvector proves the exact statement of `\label{lem:bound-A-B}`
   without modifying any theorem hypothesis or conclusion.

2. **Companion-matrix coordinate ordering (`\label{eq:A-B}` and `\label{eq:mix}`)**:
   `Papers/arxiv_2505_02336/CompanionMatrices.lean` indexes the state vector
   `MovingHole.wordCountVec ω k` in ascending shift order `(|\Sigma_{k+1}^\om|, \dots, |\Sigma_{k+m}^\om|)`,
   which is the order-reversal conjugate of the matrices written in `\label{eq:A-B}` and
   `\label{eq:mix}` and preserves all spectra, characteristic polynomials, Perron roots,
   primitivity, and `ℓ¹` norms.

3. **Zero-based indexing of alternating stretch lengths**:
   `MovingHole.alternatingStretchSet b m p q` indexes the positive stretch sequences `p, q : ℕ → ℕ`
   starting at `n = 0` (`p 0, q 0` correspond to `p₁, q₁` in the 1-based notation of Section 4).
   All hypotheses and dimension formulas in `Papers/arxiv_2505_02336/IntermediateValue.lean` are
   mathematically equivalent to the 1-based statements.

## Source & Attribution

- **Title**: *Open dynamical systems with a moving hole*
- **Author(s)**: Derong Kong, Beibei Sun, Zhiqiang Wang
- **Copyright**: Copyright © 2025 Derong Kong, Beibei Sun, Zhiqiang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02336 (`arXiv:2505.02336v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Reusable Layer 3 Infrastructure

Reusable fractal-geometry, symbolic-metric, Perron–Frobenius, joint-spectral-radius, and ergodic
subadditive infrastructure lives in Layer 3 (`PaperLib/`), while the paper-specific moving-hole
theory lives in Layer 4 (`Papers/arxiv_2505_02336/`):

| Layer | Module | Role |
|---|---|---|
| Layer 3 | `PaperLib.MeasureTheory.Geometric.CompactDimension` | Six-dimension inequalities (`lowerDim`, `dimH`, `lowerBoxDim`, `packingDim`, `upperBoxDim`, `assouadDim`), Ahlfors–David regularity |
| Layer 3 | `PaperLib.MeasureTheory.Geometric.SymbolicFrostman` | Ultrametric symbolic Frostman lemma and full-space Hausdorff dimension evaluation |
| Layer 3 | `PaperLib.LinearAlgebra.Matrix.JointSpectralRadius` | Joint spectral radius `Matrix.jointSpectralRadius` and Lagarias–Wang finiteness property |
| Layer 3 | `PaperLib.LinearAlgebra.Matrix.PerronReducible` | Perron roots of nonnegative and irreducible matrices |
| Layer 4 | `Papers.arxiv_2505_02336.SymbolicWords` | Symbolic survivor sets (`symbolicSurvivor`, `survivorWords`, `survivorWordsExt`), counting estimates (`lem:b-1<b`, `lem:key-estimate`), De Bruijn `transitionMatrix` (`lem:counting`), PO/TD families & recurrences (`lem:bound-cardinality`) |
| Layer 4 | `Papers.arxiv_2505_02336.Symbolic` | Geometric `b`-adic coding (`basicInterval`, `baseProj`, `survivorSet`, `dynSurvivorSet`), Cantor properties, countable symmetric difference, dimension equality |
| Layer 4 | `Papers.arxiv_2505_02336.PisotRoots` | `poPoly`, `tdPoly`, `mixPoly`, Pisot roots `poRoot`, `tdRoot`, `mixRoot` (`lem:pisot-number`), weighted log inequality (`lem:inequality`) |
| Layer 4 | `Papers.arxiv_2505_02336.CompanionMatrices` | `poMatrix`, `tdMatrix`, `mixMatrix` (`eq:A-B`, `eq:mix`) and `Matrix.perronRoot` identifications |
| Layer 4 | `Papers.arxiv_2505_02336.MatrixCones` | `simplexCone`, `ratioCone`, `lowerRatioCone` (`eq:V`), cone sharpness counterexample, `ℓ¹` power bounds (`lem:bound-A-B`) |
| Layer 4 | `Papers.arxiv_2505_02336.PrimitiveProducts` | Primitivity of `poMatrix` and `(poMatrix)^p * (tdMatrix)^q` (`lem:matrix-A-B`), block Perron-root limit |
| Layer 4 | `Papers.arxiv_2505_02336.GeneralDimension` | Exact `dimH`, `lowerBoxDim`, `packingDim`, `upperBoxDim` formulas (`general-result`), ergodic coincidence (`rem:dim-equal`), `prop:Ahlfors-regular`, `m = 1` Moran and constant-hole SFT regularity (`rem:multifractal` (i)) |
| Layer 4 | `Papers.arxiv_2505_02336.OverlapBounds` | `wordCountVec`, global/finite-horizon/eventual PO/TD bounds (`prop:TD-PO`, `rem:TD-PO`), universal Pisot bounds (`lem:bound-cardinality-2`, `eq:bound-c`, `rem:multifractal` (ii)), mixed-pattern bounds (`eq:mix`) |
| Layer 4 | `Papers.arxiv_2505_02336.ExtremeDimensions` | Universal `lowerDim`/`assouadDim` sandwich bounds (`prop:bound-dimension`, `thm:intermediate value` (i)), exact extremal evaluations under unbounded PO/TD stretches (`prop:dim-L-A`) |
| Layer 4 | `Papers.arxiv_2505_02336.Regularity` | `thm:H=P=B=AOP` (i)–(ii), `rem:eventually-PO`, density-1 PO/TD characterizations and sharpness (`eq:almost-PO`), periodic class `L_{p,q}` and density (`thm:L-p-q`), `IsMixedPattern` regularity (`eq:mix`) |
| Layer 4 | `Papers.arxiv_2505_02336.SymbolicMetric` | Symbolic ultrametric `holeSeqDist` (`eq:metric-varrho`), `digitSeqDist`, `alternatingStretchSet`, causal right-digit section, `dim_H L({p_n}, {q_n}) ≥ 1/m` (`lem:dimension-L`) |
| Layer 4 | `Papers.arxiv_2505_02336.BlockRatioSequences` | Explicit stretch sequences `caseOneSeqP/Q`, `caseTwoSeqP/Q` realizing prescribed block-ratio limits (`eq:limit-s-t`, `eq:limit-0`) |
| Layer 4 | `Papers.arxiv_2505_02336.AlternatingStretch` | Uniform control bounds (`lem:control`) and exact `dimH`/`packingDim` formulas (`prop:intermediate`) on `alternatingStretchSet` |
| Layer 4 | `Papers.arxiv_2505_02336.IntermediateValue` | Extreme local dimensions & bounded-stretch sharpness (`prop:dim-L-A`), intermediate value theorem & strict 4-dimension inequality (`thm:intermediate value` (i)–(iii)) |
| Layer 4 | `Papers.arxiv_2505_02336.TwoHoleSurvivor` | Two-hole survivor sets `twoHoleSurvivorSet` / `twoHoleDynSurvivorSet`, periodic-block Moran lower bound (`lem:notsharplowerbound`) |
| Layer 4 | `Papers.arxiv_2505_02336.Diophantine` | Shrinking targets `W({B_n})`, badly approximable sets `K({B_n})` (`def:Gamma`, `thm:otwillappro`, `rem:K(Bn)`), `dimH K(y) = 1`, non-recurrence sets `E(φ)` (`thm:notrecurrence`) |
| Layer 4 | `Papers.arxiv_2505_02336.JointSpectralFiniteness` | `adjacencyMatrixSet`, joint spectral radius evaluation, Lagarias–Wang finiteness property, infinitely many realizing blocks (`thm:finiteness property`) |

## Source Fidelity Summary

| Source Item | Section / Label | Lean Declaration(s) | Module | Fidelity |
|---|---|---|---|---|
| Symbolic coding & counting | §1.1, §2 `\label{lem:b-1<b}`, `\label{lem:counting}` | `MovingHole.survivorSet`, `card_survivorWords_succ_bounds`, `card_survivorWordsExt_key_estimate`, `card_survivorWords_eq_sum_prod` | `Symbolic`, `GeneralDimension` | Exact |
| General dimension formulas | §1.1 `\label{general-result}`, `\label{prop:Ahlfors-regular}` | `MovingHole.general_dimension_survivorSet`, `ae_tendsto_and_dimensions_eq_of_ergodic`, `isAhlforsDavidRegularSet_survivorSet_of_bounds`, `six_dimensions_survivorSet_const` | `GeneralDimension` | Exact |
| Pisot roots & companion cones | §3 `\label{lem:pisot-number}`, `\label{prop:TD-PO}` | `MovingHole.isPisot_poRoot`, `isPisot_tdRoot`, `perronRoot_poMatrix`, `exists_bound_simplexCone_pow`, `exists_card_survivorWords_bounds_po_td`, `card_survivorWords_td_le_le_po` | `PisotRoots`, `CompanionMatrices`, `MatrixCones`, `OverlapBounds` | Exact |
| Ahlfors regularity, density-1, `L_{p,q}` | §1.1 `\label{thm:H=P=B=AOP}`, §5 `\label{eq:almost-PO}`, `\label{eq:mix}` | `MovingHole.ahlforsRegular_and_isPisot_of_isProgressivelyOverlapping`, `isAhlforsDavidRegularSet_survivorSet_of_isEventuallyTotallyDistinct`, `dimensions_survivorSet_of_tendsto_poPositionCount`, `isAhlforsDavidRegularSet_survivorSet_of_mem_periodicOverlapSet`, `closure_periodicOverlapDim_eq_Icc`, `ahlforsRegular_and_isPisot_of_isMixedPattern` | `Regularity` | Exact |
| Intermediate value & 4-dim gap | §1.1 `\label{eq:metric-varrho}`, §4 `\label{prop:bound-dimension}`, `\label{lem:dimension-L}` | `MovingHole.survivorSet_dimension_bounds`, `exists_wordCountVec_control_bounds`, `dimH_and_packingDim_of_mem_alternatingStretchSet`, `assouadDim_of_mem_alternatingStretchSet_unbounded_po`, `dimH_alternatingStretchSet_ge`, `dimH_levelSet_hausdorff_ge`, `dimH_strictFourDimSet_hausdorff_ge`, `intermediate_value_survivorSet` | `ExtremeDimensions`, `SymbolicMetric`, `BlockRatioSequences`, `AlternatingStretch`, `IntermediateValue` | Exact |
| Badly approximable & non-recurrence | §1.2 `\label{def:Gamma}`, §6 `\label{lem:notsharplowerbound}` | `MovingHole.le_dimH_twoHoleSurvivorSet`, `dimH_badlyApproxSet_eq_one_iff_of_tendsto_diam`, `dimH_nonDenseOrbitSet_eq_one`, `dimH_nonRecurrenceSet_eq_one_iff_of_tendsto` | `TwoHoleSurvivor`, `Diophantine` | Exact |
| Joint spectral finiteness | §1.3 `\label{eq:joint spectral radius}`, §5 `\label{lem:matrix-A-B}` | `MovingHole.isPrimitive_pow_mul_pow`, `jointSpectralRadius_adjacencyMatrixSet`, `hasJointSpectralFiniteness_adjacencyMatrixSet`, `infinite_nonconst_realizing_blocks_adjacencyMatrixSet` | `PrimitiveProducts`, `JointSpectralFiniteness` | Exact |
