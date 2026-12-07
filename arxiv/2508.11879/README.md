# Formalization of `arXiv:2508.11879`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hugh Dennin's *"Derivatives of padded Schubert polynomials through pipe dreams"* (`arXiv:2508.11879`). All declarations live in `namespace Papers.arxiv_2508_11879`, use canonical `Mathlib` and `PaperLib` carriers (`SymmInf`, `PipeDream`, `IsDominant`, `lehmerCode`, `coxeterLength`, `inversionFinset`, `codeDiagram`, `schubertPoly`, `LeftWeakLE`/`RightWeakLE`, `IsSl2Triple`, `MvPolynomial`), and compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conjecture axioms.

## Source & Attribution

- **Title**: *Derivatives of padded Schubert polynomials through pipe dreams*
- **Author(s)**: Hugh Dennin
- **Copyright**: Copyright © 2025 Hugh Dennin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11879 (`arXiv:2508.11879v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **Complete coverage**: Formalizes every compiled definition, construction, lemma, proposition, theorem, corollary, and figure witness across Sections 1–4 of `arXiv:2508.11879`.
- **Step-operator discrepancy (see [Formalization Notes](#formalization-notes))**: At `4_delta_bijection.tex:253`, the literal phrasing of `φ_{*,k}(P, p)` tests whether `slide(P, p)` is both swappable and `(*, k)`-aligned (`phiStepLiteral`). That literal condition fails on `(P₀, p₀)` of Figure `fig:Phi_A` (`phiStepLiteral_counterexample` under standard Lean axioms), violating Proposition `prop:phi props`(iii). The sharp condition matching the paper's proofs (`4_delta_bijection.tex:644, 968`) requires `slide(P, p)` to be swappable and `swap(slide(P, p))` to be `(*, k)`-aligned (`phiStep`), under which all downstream results and `thm:delta pi` hold.
- **Minor typographical notes**:
  - `2_background.tex:132` (`def:slide & swap`): the subscript `\row_q` refers to the row of `p` (`IsSlidable` uses `p.1`).
  - `2_background.tex:174-185` (`fig:slide swap`, third panel; see [Formalization Notes](#formalization-notes)): row 1 renders `1,0,1,1,0` instead of `1,0,1,1,1` at `(0, 4)` (`(1, 5)` 1-indexed), giving `215643` instead of the labeled `216543` (`swapPD` has a cross at `(0, 4)` and preserves `216543`, verified in `fig_slideSwap_witness`).
  - `3_padded_schuberts.tex:28` (`fig:dominant pos` caption): `645371` omits digit `2` from the 7-permutation `6453271` (`[5, 3, 4, 2, 1, 6, 0]` 0-indexed) shown in the figure and verified in `fig_dominantPos_witness`.

## Module Map

- [Papers/arxiv_2508_11879.lean](Papers/arxiv_2508_11879/): Public root re-export of all 13 modules.
- [PermOrder.lean](Papers/arxiv_2508_11879/PermOrder.lean): Co-inversions, Rothe diagrams, `LeftWeakLE`, `BruhatCover`, `prop:weak order`, `def:dominant`, `prop:cover lemma`, and cover index sets `coverSetA`/`coverSetB`.
- [PipeDreamMoves.lean](Papers/arxiv_2508_11879/PipeDreamMoves.lean): Infinite-quadrant pipe tracing (`northPipe`, `eastPipe`, `westPipe`, `southPipe`), `enterCol`/`exitCol`, and unique crossings (`crossingPos`).
- [PipeDreamSwap.lean](Papers/arxiv_2508_11879/PipeDreamSwap.lean): Northwest relation `IsNorthwestOfPipe`, `slidePos`/`unslidePos`, `IsSwappable`, `swapTarget`, `toggleCross`, `insertCross`, `swapPD` (`def:slide & swap`).
- [Sl2AndNabla.lean](Papers/arxiv_2508_11879/Sl2AndNabla.lean): `paddedSubspace`, derivations `deltaOp`/`nablaOp`/`hOp`, `IsSl2Triple` on `R[x; y]` and `V_λ`, `sumPDeriv`, `padPoly`, `paddedSchubert`, and `thm:nabla`.
- [PipeDreamSwapProps.lean](Papers/arxiv_2508_11879/PipeDreamSwapProps.lean): Boundary transport `toggleCross_wireExit`, `insertCross_spec`, and `eraseCross_spec`.
- [PipeDreamSwapInv.lean](Papers/arxiv_2508_11879/PipeDreamSwapInv.lean): `swapPD_order`, `swapPD_wireExit`, and `swapPD_spec` (wire permutation and reducedness invariance).
- [PipeDreamSwapTraj.lean](Papers/arxiv_2508_11879/PipeDreamSwapTraj.lean): Pipe trajectory transport, `enterCol` monotonicity/contraction, and involution `swapPD_swapPD`.
- [PaddedSchubert.lean](Papers/arxiv_2508_11879/PaddedSchubert.lean): `IsDominatedPos`, `dominatedPositions`, properties (D.1)–(D.2) (`prop:dominant pos`), pipe dream expansion of `paddedSchubert`, and witnesses for `fig:dominant pos` and `fig:padded schub`.
- [PhiZero.lean](Papers/arxiv_2508_11879/PhiZero.lean): Partition `deltaPDPairs = partZero ⊔ partA ⊔ partB`, base bijection `phiZero` (`prop:Phi_0`), `mem_partA_iff_of_le` (`prop:P_A only cares about w`), `IsAligned`, and `isAligned_isSlidable`.
- [PhiConstruction.lean](Papers/arxiv_2508_11879/PhiConstruction.lean): `sigmaRegion`, `phiStepLiteral`, repaired `phiStep`, `phiStep_props` (`prop:phi props`), `phiSeq_terminates` (`cor:phi terminates`), `phiA`/`phiB`/`phiMap`, and `phiMap_paddedWeight_eq` (`prop:Phi weights`).
- [PhiInverse.lean](Papers/arxiv_2508_11879/PhiInverse.lean): `phiA_mem_coverSetA`/`phiB_mem_coverSetB` (`lem:Phi_A/B image`), `phiStepInv` (`lem:Phi_A/B inverse`), and fiber bijections (`prop:Phi_A/B bijection`).
- [DeltaTheorem.lean](Papers/arxiv_2508_11879/DeltaTheorem.lean): `delta_paddedSchubert` (`thm:delta pi`), `delta_paddedSchubert_longestPerm`, `linearIndependent_paddedSchubert`, and `isSl2Triple_paddedSchubertSpan`.
- [DeltaWitnesses.lean](Papers/arxiv_2508_11879/DeltaWitnesses.lean): `phiStepLiteral_counterexample` and explicit figure witnesses `fig_pdExamples_witness`, `fig_slideSwap_witness`, `fig_PhiA_witness`, and `fig_PhiB_witness`.
- [Formalization Notes](#formalization-notes): Detailed record of the `4_delta_bijection.tex:253` step-condition discrepancy and the `2_background.tex:174-185` panel typo.

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| `thm:delta pi` ($\Delta$ identity) | `1_introduction.tex:16-31` | `delta_paddedSchubert`, `delta_paddedSchubert_longestPerm` |
| `thm:nabla` ($\nabla$ identity) | `1_introduction.tex:47-53` | `nablaOp_paddedSchubert`, `nablaOp_paddedSchubert_eq_sum` |
| $\mathfrak{sl}_2$-action on `V_λ` and padded Schubert span | `1_introduction.tex:54-58`, `2_background.tex` (§2.4) | `isSl2Triple_ops`, `isSl2Triple_paddedOps`, `linearIndependent_paddedSchubert`, `isSl2Triple_paddedSchubertSpan` |
| `prop:weak order` | `2_background.tex:34-43` | `leftWeakLE_tfae` |
| Pipe tracing & unique crossings | `2_background.tex:55-125` | `northPipe`, `eastPipe`, `westPipe`, `southPipe`, `enterCol`, `exitCol`, `crossing_iff_mem_inversionFinset_inv`, `crossingPos` |
| Figure `fig:pd examples` | `2_background.tex:66-107` | `fig_pdExamples_witness` |
| `def:slide & swap` | `2_background.tex:127-141` | `IsSlidable`, `slidePos`, `unslidePos`, `IsSwappable`, `swapTarget`, `swapPD`, `swapPD_spec`, `swapPD_swapPD` |
| Figure `fig:slide swap` | `2_background.tex:145-191` | `fig_slideSwap_witness` |
| `def:dominant` | `2_background.tex:200-212` | `isDominant_iff_avoids132`, `isDominant_iff_rotheDiagram_eq_youngDiagram`, `isDominant_iff_unique_pipeDream` |
| `prop:cover lemma` | `2_background.tex:220-224` | `leftWeakLE_swapPerm_mul_iff_mem_inversionFinset` |
| `def:dominant pos` | `3_padded_schuberts.tex:55-72` | `IsDominatedPos`, `lt_lehmerCode_inv_tfae`, `isDominatedPos_tfae`, `dominatedPositions` |
| `prop:dominant pos` (D.1)–(D.2) | `3_padded_schuberts.tex:74-94` | `card_dominatedPositions_row`, `crossCoords_subset_dominatedPositions` |
| Eq. `eq:padded schubert pipe dream formula` | `3_padded_schuberts.tex:33-45` | `pipeDreamPaddedWeight`, `paddedSchubert_eq_sum_reducedPipeDreams`, `paddedSchubert_longestPerm_eq_sum_reducedPipeDreams` |
| Figures `fig:dominant pos` & `fig:padded schub` | `3_padded_schuberts.tex:5-31, 96-153` | `fig_dominantPos_witness`, `fig_paddedSchub_witness` |
| `def:Phi_0` & partition | `4_delta_bijection.tex:25-48, 211-214` | `deltaPDPairs`, `partZero`, `partA`, `partB`, `partZero_union_partA_union_partB`, `phiZero` |
| `(*, k)`-alignment & `φ_{*,k}` (`def:Phi_A/B`) | `4_delta_bijection.tex:223-287` | `PairKind`, `IsAligned`, `phiStepLiteral`, `phiStep`, `phiA`, `phiB`, `phiMap` |
| `prop:P_A only cares about w` | `4_delta_bijection.tex:425-443` | `isDominatedPos_of_south_lt_west`, `mem_partA_iff_of_le`, `isAligned_A_indep` |
| `lem:aligned is slidable` | `4_delta_bijection.tex:453-469` | `isAligned_isSlidable` |
| `prop:phi props` | `4_delta_bijection.tex:618-681` | `phiStep_props` (sharp `phiStep`); `phiStepLiteral_counterexample` (literal `phiStepLiteral`) |
| `cor:phi terminates` | `4_delta_bijection.tex:685-698` | `phiSeq_terminates`, `phiTermIdx_spec` |
| `prop:Phi weights` | `4_delta_bijection.tex:845-857` | `phiMap_rowWeight`, `phiMap_paddedWeight_eq`, `phiMap_paddedWeight_div_eq` |
| `prop:Phi_0` | `4_delta_bijection.tex:862-875` | `phiZero_bijOn`, `phiZeroInv_mem_partZero`, `card_partZero_eq_card_coversTarget` |
| `prop:Phi_A/B bijection` | `4_delta_bijection.tex:880-888` | `phiA_fiber_bijOn`, `phiB_fiber_bijOn`, `card_filter_deltaPDPairs_phiMap_eq` |
| `lem:Phi_A/B image` | `4_delta_bijection.tex:892-910` | `phiA_mem_coverSetA`, `phiB_mem_coverSetB` |
| `lem:Phi_A/B inverse` | `4_delta_bijection.tex:914-1034` | `phiStepInv`, `phiStepInv_spec`, `phiStep_eq_imp_eq_phiStepInv`, `phiStep_inv_existsUnique` |
| Figures `fig:Phi_A`, `fig:Sigma_A`, `fig:Phi_B`, `fig:Sigma_B` | `4_delta_bijection.tex:52-201, 292-422, 487-616, 701-836` | `fig_PhiA_witness`, `fig_PhiB_witness` |

## Formalization Notes

### 1. Branching condition in the definition of $\varphi_{*,k}$ (`4_delta_bijection.tex:253`)

- **Source location**: `4_delta_bijection.tex:253` (`arXiv:2508.11879`), together with its impact on Proposition `prop:phi props`(iii) (`4_delta_bijection.tex:625`) and Figure `fig:Phi_A` (`4_delta_bijection.tex:52-201`).
- **Discrepancy**: The displayed definition of $\varphi_{*,k}(P, p)$ at `4_delta_bijection.tex:253` states that $\varphi_{*,k}(P, p)$ returns $\mathrm{swap}(\mathrm{slide}(P, p))$ if $\mathrm{slide}(P, p)$ is $(*, k)$-aligned and swappable, and $\mathrm{slide}(P, p)$ otherwise.

  Under this literal phrasing (`Papers.arxiv_2508_11879.phiStepLiteral`), requiring $\mathrm{slide}(P, p)$ itself to be $(*, k)$-aligned is incorrect and causes Proposition `prop:phi props`(iii) to fail even on the paper's running example in Figure `fig:Phi_A`.

- **Verified counterexample (`Papers.arxiv_2508_11879.phiStepLiteral_counterexample`)**:
  - Take $n = 7$, $\pi = w_0^7 = 7654321$ (`longestPerm 6`), $w = 2136754$ (`![1, 0, 2, 5, 6, 4, 3]` 0-indexed), $k = 7$ (`6` 0-indexed), and $(P_0, p_0)$ from Figure `fig:Phi_A` with $p_0 = (1, 4)$ (`(2, 5)` 1-indexed) and crossings `{(0, 0), (0, 4), (2, 1), (2, 3), (3, 1), (4, 1)}`.
  - All standing hypotheses hold: `IsDominant π`, `π ∈ symmSubgroup 7`, `LeftWeakLE w π`, `P₀ ∈ reducedPipeDreams 7 w`, and `IsAligned π .A 6 P₀ (1, 4)`.
  - At $p_0' = \mathrm{slide}(P_0, p_0) = (1, 3)$ (`(2, 4)` 1-indexed), the west pipe is `5` (`6` 1-indexed) and the south pipe is `4` (`5` 1-indexed). Since $w^{-1}(5) = 3 < 4 = w^{-1}(6)$ (0-indexed), $(5, 6) \notin \mathrm{Inv}(w^{-1})$, so `¬ IsAligned π .A 6 P₀ (1, 3)`.
  - Meanwhile $(P_0, (1, 3))$ is swappable with crossing at $(0, 4)$, and $\mathrm{swap}(P_0, (1, 3)) = (P_1, (0, 4))$ is `(.A, 6)`-aligned.
  - Because `phiStepLiteral` checks alignment at `slide(P₀, p₀)` instead of `swap(slide(P₀, p₀))`, it evaluates to `(P₀, (1, 3))` rather than `(P₁, (0, 4))`, producing a pair that is neither `(.A, 6)`-aligned nor in `partZero 7 π w` (since `southPipe = 4 < 5 = westPipe`, placing it in `partA`, violating Proposition `prop:phi props`(iii)).
  - Formalized and proved under standard Lean axioms in `Papers/arxiv_2508_11879/DeltaWitnesses.lean` (`phiStepLiteral_counterexample`).

- **Repair**: The sharp condition used implicitly in the proofs of `prop:phi props` (`4_delta_bijection.tex:644`) and `lem:Phi_A/B inverse` (`4_delta_bijection.tex:968`) requires $\mathrm{slide}(P, p)$ to be **swappable** and **$\mathrm{swap}(\mathrm{slide}(P, p))$** to be $(*, k)$-aligned. Formalized as `Papers.arxiv_2508_11879.phiStep` (`Papers/arxiv_2508_11879/PhiConstruction.lean`), under which `prop:phi props`, `cor:phi terminates`, `prop:Phi weights`, `lem:Phi_A/B image`, `lem:Phi_A/B inverse`, `prop:Phi_A/B bijection`, `thm:delta pi`, and the full Figure `fig:Phi_A` and `fig:Phi_B` chains (`fig_PhiA_witness`, `fig_PhiB_witness`) hold unconditionally under standard Lean axioms.

### 2. Third panel of Figure `fig:slide swap` (`2_background.tex:174-185`)

- **Source location**: `2_background.tex:174-185` (`arXiv:2508.11879`, third panel of Figure `fig:slide swap`).
- **Discrepancy**: For the running example $w = 216543$ (`![1, 0, 5, 4, 3, 2]` 0-indexed), $P \in \mathrm{PD}(w)$ has crossings `{(0, 0), (0, 2), (0, 3), (1, 3), (2, 0), (2, 1), (3, 1)}` and marked bump $p = (0, 4)$ (`(1, 5)` 1-indexed). Performing $\mathrm{swap}(P, p)$ places a cross at $p = (0, 4)$ and a bump at $q = (2, 0)$ (`(3, 1)` 1-indexed). However, row 1 of the third panel (`2_background.tex:175`) draws `1,0,1,1,0` instead of `1,0,1,1,1`, leaving `(0, 4)` (`(1, 5)` 1-indexed) as a bump while labeling the west boundary with `2,1,6,5,4,3` (`2_background.tex:183`).
- **Verified comparison (`Papers.arxiv_2508_11879.fig_slideSwap_witness`)**:
  - The literal TikZ diagram `{(0, 0), (0, 2), (0, 3), (1, 3), (2, 1), (3, 1)}` has wire permutation `215643` (`![1, 0, 4, 5, 3, 2]`), which differs from the labeled permutation `216543` (`w`).
  - Restoring the crossing at `(0, 4)` (`1,0,1,1,1` in row 1) gives `swapPD P (0, 4)`, which is reduced and preserves `wirePerm = w = 216543`, verified in `Papers/arxiv_2508_11879/DeltaWitnesses.lean` (`fig_slideSwap_witness`).
