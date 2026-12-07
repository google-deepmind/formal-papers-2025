# Formalization of `arXiv:2507.20847v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace arrangements*
- **Author(s)**: Chaithra P, Shushma Rani, R. Venkatesh
- **Copyright**: Copyright © 2026 Chaithra P, Shushma Rani, R. Venkatesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20847 (`arXiv:2507.20847v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled definitions, propositions, theorems, corollaries, examples, figures, and counterexamples from `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`, October 2026), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `arXiv:2507.20847v2`, the authors incorporated fixes for several `v1` discrepancies—correcting the unmarked chordal PEO neighbor condition to $i_s \in N_G(i_r)$ and $b^{\boldsymbol{\lambda}}_j = \sum_{i < j,\, i \in N_G(j)} \ell(\boldsymbol{\lambda}_i)$, explicitly indexing $I^{\mathrm{mark}}_q(\mathscr{A}, x)$ by $q$ and restating Section 7 Corollary 2 as $I_{-q}(\mathscr{A}, -x)^{-q} \ge 0$ for $q \in \mathbb{Z}_{\ge 1}$, updating the Cauchy–Davenport lower bound to $\min(q, \sum m_i - n + 1)$, and replacing the `v1` conjecture in Section 8 with an explicit 6-vertex simple even hypergraph counterexample disproving the converse of Proposition `nonnegative`—all of which are formalized here (`EvenHypergraphCounterexample.lean`, `ArrangementColoring.lean`, `ArrangementExamples.lean`).

Two remaining local mathematical discrepancies in the compiled `v2` source are documented in [`## Formalization Notes`](#formalization-notes); for each one, the formalization provides both a formal counterexample to the literal printed expression and a proof of the sharp repaired statement (with all downstream results proved without omitting any compiled claim).

## Formalization Notes

1. **Support condition in marked arrangement colorings (Section 7, `main-myversionupdatedoct26.tex:1441–1442`, `arXiv:2507.20847v2`)**:
   - *Printed text*: Condition (iii) of the definition of an $S$-marked $q$-coloring of a subspace arrangement $\mathscr{A}$ associated to $\mathbf{m} = (m_1, \dots, m_n)$ requires that for every $H_s \in \mathscr{A}$ there is no tuple $(x_1, \dots, x_n) \in H_s$ with $x_j \in C_j$ for all $1 \le j \le n$.
   - *Observation & counterexample*: When $\mathrm{supp}(\mathbf{m}) \subsetneq [n]$, some coordinate $j_0$ has $m_{j_0} = 0$ and thus $C_{j_0} = \emptyset$, making $x_{j_0} \in C_{j_0}$ vacuously false for every subspace $H_s$ (even those supported inside $\mathrm{supp}(\mathbf{m})$). For $n = 3$, $\mathscr{A} = \{\{x_1 = x_2\}\}$, $S = \emptyset$, $\mathbf{m} = (1, 1, 0)$, and $q = 2$, the literal condition counts $4$ colorings (`Papers.arxiv_2507_20847.markedArrColoringCountLiteral_err1_eq_four`), whereas the hypergraph chromatic count and clan formula give $2$ (`Papers.arxiv_2507_20847.markedChromaticCount_err1Hypergraph_eq_two`, `Papers.arxiv_2507_20847.markedArrColoringCountLiteral_err1_ne_markedArrColoringCount`).
   - *Repair*: Restricting to subspaces $H_s$ with $\mathrm{supp}(H_s) \subseteq \mathrm{supp}(\mathbf{m})$ and quantifying $x_j \in C_j$ over $j \in \mathrm{supp}(\mathbf{m})$ (`Papers.arxiv_2507_20847.IsMarkedArrColoring`, matching `main-myversionupdatedoct26.tex:1548–1551, 1661–1663`) restores both the hypergraph coincidence (`Papers.arxiv_2507_20847.markedArrColoringCount_hypergraphArr_eq`, `Papers.arxiv_2507_20847.markedArrChromaticPoly_hypergraphArr_eq`) and Theorem `mainthmarrangement` (`Papers.arxiv_2507_20847.exists_threshold_markedArrColoringCount_eq_eval_markedArrChromaticPoly`).

2. **Falling factorials, normalization, and summation limit in Read's cycle formula (Section 4, `main-myversionupdatedoct26.tex:1033–1034`, `arXiv:2507.20847v2`)**:
   - *Printed text*: The cycle formula for $C_n$ prints ordinary powers $(m_i)^k$ and $(q)^{m_i+k}$ instead of falling factorials $(m_i)_k$ and $(q)_{m_i+k}$, omits $1/\prod_{i=1}^n m_i!$, and sums $k$ up to $n$ instead of $\min_{1 \le i \le n} m_i$.
   - *Counterexamples & repair*: Both the literal formula on $C_3$, $\mathbf{m} = (1, 1, 1)$, $q = 3$ (`Papers.arxiv_2507_20847.readCycleLiteral_cycleGraph_three_ones_ne`) and the falling-factorial formula without $1/\prod_i m_i!$ on $C_3$, $\mathbf{m} = (2, 1, 1)$, $q = 4$ (`Papers.arxiv_2507_20847.readCycleNoFact_cycleGraph_three_211_ne`) fail to match the actual counts $6$ and $12$. With falling factorials, $1/\prod_i m_i!$, and upper bound $\min_i m_i$ (for $n \ge 3$), the identity holds for all $q \in \mathbb{N}$ with $m_r + m_{r+1} \le q$ (`Papers.arxiv_2507_20847.markedChromaticCount_cycleGraph_eq_eval_readCyclePoly`, `Papers.arxiv_2507_20847.eval_readCyclePoly_eq_readFormula`) and as an identity in $\mathbb{Q}[q]$ (`Papers.arxiv_2507_20847.markedChromaticPoly_cycleGraph_eq_readCyclePoly`).

## Module Architecture

### Reusable Library Foundations (`PaperLib`)

- `PaperLib.Geometry.HyperplaneArrangement.SubspaceArrangement`: finite subspace arrangements over fields, intersection lattice `subspaceFlatFinset`, characteristic polynomial `charPolySubspace`, and Rota's sign-alternation theorem (`sign_eval_neg_charPolySubspace_nonneg`) for hyperplane arrangements.
- `PaperLib.Geometry.HyperplaneArrangement.SubspaceFiniteField`: integer-matrix subspace arrangements `intSubspaceArr`, finite-field complements `intModComplement`, and the finite-field counting theorem (`exists_charPolySubspace_eval_eq_natCard_modComplement_of_ringChar_ge`).

### Paper Modules (`Papers.arxiv_2507_20847`)

All paper-specific declarations live inside `namespace Papers.arxiv_2507_20847` and are re-exported by `Papers/arxiv_2507_20847.lean`:

| Module | Contents |
|---|---|
| `DefsSeries.lean` | Supports, weights, monomial degrees, binomial polynomials `binomPoly`, `SeriesNonneg`, `evalNegX`, `subsetSeries`, and `orderedMultisetPartitions` |
| `DefsHypergraph.lean` | Simple hypergraphs, `indepPoly`, `markedIndepSeries`, `IsMarkedColoring`, `markedChromaticPoly`, `blowupHypergraph`, `IsIndepSystem`, `complexHypergraph`, and `IsEvenHypergraph` |
| `DefsArrangement.lean` | Subspace supports `subspaceSupp`, hypergraph arrangement matrices, `IsMarkedArrColoring`, clan arrangements `clanArrMatrices`, `markedArrChromaticPoly`, and arrangement generating/independence series `markedArrIndepSeriesAt` |
| `BinomialSeries.lean` | Section 2 `keyprop` and `Observation`; Section 3 Figure 1; Section 4 `props6`, Theorem `expmarkedindp`, and single-edge Example `impexample` |
| `ChromaticReduction.lean` | Section 5 Proposition `ordinarychormatic`, four-vertex example, and Section 4/5 chordal PEO theorems (`peomarked`, unmarked specialization, and non-degenerate witness `nonvacuity_chordal_peo_path3Graph`) |
| `CycleColoring.lean` | Section 4 Read cycle multi-coloring formula for `C_n` (`n ≥ 3`) via Johnson-scheme harmonic eigenspaces, plus cycle-formula counterexamples |
| `ArrangementColoring.lean` | Section 7 characteristic polynomial equality for hypergraph arrangements, hypergraph marked polynomial coincidence, `mainthmarrangement`, support-condition counterexample, `I_q(𝒜, x)^q` identity, Corollary 1, and `v2` Corollary 2 (`I_{-q}(𝒜, -x)^{-q} ≥ 0`) |
| `ArrangementExamples.lean` | Section 1 `m = (2, 2, m₃)` formula for `x + y = z`, Section 7 Example `numberthyexample` (including `finsetSum_card_bounds_min`), and Section 7 `S`-marked clan definitions and examples (`MarkedClanArrIdx`) |
| `ArrangementErrata.lean` | Witnesses showing genuine `q`-dependence of `I_q(𝒜, x)` (`{x₀ = 0}`) and a negative coefficient in `I₂(𝒜, -x)⁻¹` (`{x₀ + x₁ = x₂}`) |
| `IndependenceSystems.lean` | Section 6 Proposition `indsys`, two TikZ examples, independence-system theorem; Section 7 Corollary 3 `graphnonnegative`; Section 8 equivalence, even-hypergraph necessary condition, non-vacuity witnesses, and Read cycle polynomial bridge |
| `EvenHypergraphCounterexample.lean` | Section 8 `v2` 6-vertex simple even hypergraph counterexample (`coeff_212211_negInv_sec7Counterexample = -1`) and refutation `not_converse_seriesNonneg_of_isEvenHypergraph` |

## Correspondence with Source Preprint

| Source Item (`main-myversionupdatedoct26.tex`, `v2`) | Lean Declaration (`Papers.arxiv_2507_20847.*`) |
|---|---|
| §1 Thm 1 (L268–273) & §4 Thm `expmarkedindp` (L957–976) | `coeff_markedIndepSeries_pow_eq_eval_markedChromaticPoly`, `coeff_markedIndepSeries_natPow_eq_markedChromaticCount` |
| §1 Thm 2 (L280–288) & §7 Thm `mainthmarrangement` (L1646–1674) | `exists_threshold_markedArrColoringCount_eq_eval_markedArrChromaticPoly` |
| §1 `m = (2, 2, m₃)` formula (L302–312) | `markedArrColoringCount_add3_two_two`, `markedArrChromaticPoly_add3_two_two` |
| §2 Prop `keyprop` (L349–384) | `coeff_subsetSeriesPow_eq_sum`, `subsetSeriesPow_coeff_is_poly` |
| §2 Observation (L395–396) | `polynomial_eq_of_infinite_eval_eq`, `polynomial_rat_eq_of_infinite_eval_eq` |
| §3 Figure 1 Example (L482–494) | `fig1Hypergraph`, `markedIndepSeries_fig1Hypergraph` |
| §4 Prop `props6` (L913–951) | `markedChromaticCount_eq_sum_card_markedIndepPartitions`, `markedChromaticCount_eq_eval_markedChromaticPoly` |
| §4 Example `impexample` (L978–991) | `markedChromaticPoly_singleEdgeHypergraph`, `eval_neg_one_markedChromaticPoly_singleEdgeHypergraph_two` |
| §4 Chordal PEO Example (L1019–1029) | `markedChromaticPoly_chordal_peo_unmarked`, `nonvacuity_chordal_peo_path3Graph` |
| §4 Read Cycle Example (L1031–1042) | `markedChromaticCount_cycleGraph_eq_eval_readCyclePoly`, `markedChromaticPoly_cycleGraph_eq_readCyclePoly`, `eval_readCyclePoly_eq_readFormula` (repaired); `readCycleLiteral_cycleGraph_three_ones_ne`, `readCycleNoFact_cycleGraph_three_211_ne` |
| §5 Prop `ordinarychormatic` (L1065–1097) | `markedChromaticCount_eq_sum_blowup`, `markedChromaticPoly_eq_sum_blowup` |
| §5 4-vertex Example (L1168–1240) | `ex4Hypergraph`, `markedChromaticCount_ex4Hypergraph`, `markedChromaticPoly_ex4Hypergraph` |
| §5 Thm `peomarked` (L1253–1260) | `markedChromaticPoly_chordal_peo`, `nonvacuity_chordal_peo_path3Graph` |
| §6 Prop `indsys` (L1274–1297) | `complexHypergraph_hasNonemptyEdges`, `indepFinset_complexHypergraph`, `isSimpleHypergraph_complexHypergraph_iff` |
| §6 TikZ Examples (L1301–1358) | `edgeSet_complexHypergraph_indepExample1`, `edgeSet_complexHypergraph_indepExample2` |
| §6 Thm (L1362–1370) | `subsetSeries_eq_markedIndepSeries_complexHypergraph`, `coeff_subsetSeriesPow_eq_eval_markedChromaticPoly` |
| §7 Thm `χ_{𝒜_G} = Π_G` (L1412–1426) | `charPolySubspace_hypergraphSubspaceArr_eq`, `eval_charPolySubspace_hypergraphArr_eq_chromaticCount` |
| §7 Def `I^{mark}_q(𝒜, x)^q` (L1460–1468) | `markedArrChromaticPoly_zero`, `binomialPow_markedArrIndepSeriesAt`, `markedArrIndepSeriesAt_zeroHyperplane_one_ne_two` |
| §7 Prop `Π^{mark}_{𝒜_G} = Π^{mark}_G` (L1487–1493) | `markedArrColoringCount_hypergraphArr_eq`, `markedArrChromaticPoly_hypergraphArr_eq` (with support-condition counterexample `markedArrColoringCountLiteral_err1_ne_markedArrColoringCount`) |
| §7 Example `numberthyexample` (L1506–1526) | `finsetSum_card_bounds_min`, `finsetSum_card_bounds`, `markedArrColoringCount_sumHyperplane_eq_sum`, `markedArrColoringCount_sumHyperplane_le` |
| §7 Clan Def & Examples (L1533–1583) | `markedClanArrMatrices`, `clanDim_clanEx1`, `card_markedClanArrIdx_clanEx1_empty`, `card_markedClanArrIdx_clanEx1_univ`, `card_clanArrIdx_clanEx1`, `clanDim_clanEx2`, `card_markedClanArrIdx_clanEx2`, `card_clanArrIdx_clanEx2` |
| §7 Cor 1 (L1678–1685) | `markedArrChromaticPoly_empty_eq` |
| §7 Cor 2 (L1694–1704) | `seriesNonneg_evalNegX_markedArrIndepSeriesAt_neg`, `sign_eval_neg_markedArrChromaticPoly_nonneg_of_hyperplane`, `nonvacuity_cor2_err1Mat`, `not_seriesNonneg_negInv_markedArrIndepSeriesAt_add3_two` |
| §7 Cor 3 `graphnonnegative` (L1706–1708) | `seriesNonneg_evalNegX_hypergraphOfGraph_neg_int`, `seriesNonneg_evalNegX_hypergraphOfGraph_neg_nat` |
| §8 Observation (L1719) | `seriesNonneg_evalNegX_forall_neg_nat_iff` |
| §8 Prop `nonnegative` (L1721–1730) | `isEvenHypergraph_of_seriesNonneg_evalNegX_neg_one`, `nonvacuity_completeGraph_three`, `witness_singleEdgeHypergraph_three_not_seriesNonneg` |
| §8.1 Counterexample (L1732–1859) | `sec7CounterexampleHypergraph`, `isSimpleHypergraph_sec7CounterexampleHypergraph`, `isEvenHypergraph_sec7CounterexampleHypergraph`, `evalNegX_markedIndepSeries_sec7Counterexample`, `coeff_212211_negInv_sec7Counterexample`, `not_seriesNonneg_negInv_sec7Counterexample`, `not_converse_seriesNonneg_of_isEvenHypergraph` |
