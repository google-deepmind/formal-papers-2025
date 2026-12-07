# Formalization of `arXiv:2507.22981v1`: *An $N$-independent tensor decomposition for SU($N$)*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *An $N$-independent tensor decomposition for SU($N$)* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl, and Bernanda Telalovic. All declarations live inside `namespace Papers.arxiv_2507_22981` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Young diagram, Littlewood–Richardson, symmetric function, and classical-group representation carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *An $N$-independent tensor decomposition for SU($N$)*
- **Author(s)**: Stefan Keppeler, Malin Sjodahl, Bernanda Telalovic
- **Copyright**: Copyright © 2025 Stefan Keppeler, Malin Sjodahl, Bernanda Telalovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22981 (`arXiv:2507.22981v1`); arXiv hep-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axioms**: Every theorem in `Papers/arxiv_2507_22981` is proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no custom or external literature axioms.
- **Compiled source coverage**: The formalization covers every mathematical definition, algorithm, proof argument, appendix derivation, diagram interpretation, and worked example in the compiled source `main.tex` (Sections 2–6, Definition 1, Algorithms 1–5, Appendices A–D, Figure 1, and eqs. (2.1)–(6.2) plus `precomputed_pairs.sty`).
- **Algorithm 5 Step 4 (`main.tex:1755`)**: A statement discrepancy was identified in Step 4 of Algorithm 5 regarding the `N_min` shift induced by a linking sequence that fails admissibility to the right of the separating bar. The literal rule shifts the accumulated Step-1 `N_min` (`T.bar.minRank`), which excludes valid summands when earlier barred rows were subsequently deleted. The formalization proves the exact counterexample `Papers.arxiv_2507_22981.alg5_step4_shift_counterexample` and formalizes Algorithm 5 using the repaired threshold `PairPairTableau.minRank`, shifting the transition row count `transMinRank` instead. Under this repaired threshold, all general-$N$ bijections, multiplicity identities, representation decompositions for `GL(N)`, `SL(N)`, `U(N)`, and `SU(N)`, and worked examples hold. See [Formalization Notes](#formalization-notes).

## Module Overview

Export module: [Papers/arxiv_2507_22981.lean](Papers/arxiv_2507_22981/)

| Module | Source correspondence (`main.tex`, `arXiv:2507.22981v1`) | Main contents |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 2, 3 (Def. 1), 4; Appendix A | `IsAdmissibleSeq`, `isAdmissibleSeq_iff_isLatticeWord`, `barredDiagram`, `YoungDiagramPair`, `minRank`, `toYoungDiagram`, `toDominantWeight`, `SU(N)` character conjugation (eqs. (2.2), (2.4), (4.1)). |
| `PairDimension.lean` | Section 4.1 (eq. 4.3) | King's rational dimension polynomial `YoungDiagramPair.pairDimension`, edge specializations, `pairDimension_eq_weylDimension`, and the `((2,1), (1,1))` dimension check at `N = 4, 5`. |
| `ColumnMultiplication.lean` | Section 3 (Alg. 1–2, eqs. 3.5–3.6); Appendix B | `RowMultTableau`, `ColSkewTableau`, transpose equivalence, `c^ν_{λ,μ} = c^{T(ν)}_{T(λ),T(μ)}`, step-by-step column multiplication, `SU(N)` reduction, and the `(2,1) ⊗ (2,1)` octet benchmark. |
| `FixedPair.lean` | Section 4 (generalized width map); Sections 5–6; Appendix A | Executable trimmed partition enumerator `partLists`, vertical-strip checker `isVertStripBool`, `fixedPairDiagram N width P`, and inverse `recoverPair N width d`. |
| `ColStepChain.lean` | Section 3 (Alg. 2); Appendix B | Monotone `ColStepChain`, column reading word `colStepWord`, bijection `colStepChainEquivLRTableau`, and `natCard_colStepChain`. |
| `PairOrdMultiplication.lean` | Section 5.1 (Alg. 3) | `PairOrdTableau`, `pairOrdColWord`, `pairOrdMultiplicity`, fixed-$N$ bijection `pairOrdTableauFixedEquiv`, and `GL(N)`/`U(N)`/`SU(N)` decompositions for `P ⊗ μ`. |
| `PairOrdExamples.lean` | Section 5.1 (eqs. 5.1–5.7) | Executable enumerator `pairOrdTableauxFin` and worked examples `pairOrd_example_box`, `pairOrd_example_one_one`, `pairOrd_example_two_one`, and `pairOrd_example_two_one_rank_three`. |
| `AppendixC.lean` | Appendix C | Prefix dominance `Dominates`, two-step reduced column words `twoStepReducedColWord`, Observation (a) (`dominates_twoStepColWord_iff_reduced`), and Observation (b) (`dominates_twoStepColWord_iff_rowComplement`). |
| `BarredMultiplication.lean` | Section 5.2 (Alg. 4); Appendix C | `PairBarTableau`, `pairBarColWord`, barred-to-negative column sequence equivalence, fixed-$N$ bijection `pairBarTableauFixedEquiv`, and `GL(N)`/`U(N)`/`SU(N)` decompositions for `P ⊗ \overline{μ}`. |
| `BarredExamples.lean` | Section 5.2 (eqs. 5.8–5.14); Appendix C (eqs. C.1–C.4) | Injectivity `YoungDiagramPair.toDominantWeight_injective`, conjugation symmetry `pairBarMultiplicity_eq_pairOrdMultiplicity_conj`, executable `pairBarTableauxFin`, and worked examples `pairBar_example_box`, `pairBar_example_two_one`, `pairBar_example_two_one_appendixC`. |
| `LinkingSequence.lean` | Section 6 (Alg. 5 Steps 3–4); Appendix D, Figure 1 | `linkingMinShift`, transition heights `transMinRank`, `linkingLeft`/`linkingRight`/`linkingSeq`, row-count bound `rowCount_bound_of_dominates_linkingSeq`, and benchmarks eqs. (D.1)–(D.3). |
| `AppendixD.lean` | Appendix D, Figure 1 | General fixed-$N$ column-word reduction `twoStepReducedColWord_fixed_eq_linkingSeq`, `dominates_twoStepColWord_fixed_iff_linkingSeq`, and barred-prefix fixed-$N$ bridges. |
| `PairMultiplication.lean` | Section 6 (Alg. 5); Appendix D | `PairPairTableau` with repaired `PairPairTableau.minRank`, `pairPair_colStepWord_admissible_iff`, `pairPairTableauFixedEquiv`, and `pairPairMultiplicity_eq_natCard_lrTableau`. |
| `AppendixA.lean` | Section 2 (eq. 2.1); Section 6; Appendix A | `GL(N)`, `SL(N)`, `U(N)`, and `SU(N)` pair-pair decompositions, commutativity/conjugation symmetries, and determinant-power cancellation (`nonempty_equiv_detCancel_pairPair_output`, `nonempty_equiv_detCancel_fixedPairDiagram`). |
| `PairExamples.lean` | Section 6 (eqs. 6.1–6.2, Alg. 5 Step 4); `precomputed_pairs.sty` | Executable enumerator `pairPairTableauxFin`, Section 6 examples `pairPair_example_box` and `pairPair_example_two_one`, and Step-4 counterexample `alg5_step4_shift_counterexample`. |

## Formalization Notes

This document records statement discrepancies identified between the compiled source `main.tex` (`arXiv:2507.22981v1`) and the Lean 4 formalization in `Papers/arxiv_2507_22981/`.

### 1. Algorithm 5, Step 4 (`main.tex:1755`): Shifting Accumulated `N_min` vs. Transition Row Count

### Source statement

In Section 6, Algorithm 5 (`main.tex:1755`), when the linking sequence `(L | R)` constructed at the transition from the barred multiplication (Step 1) to the first ordinary column (Step 2) fails admissibility to the right of the separating bar, Step 4 literally instructs:

> "inadmissible to the right of the separating bar, then increase the term's current $N_{\text{min}}$ (i.e., the number of rows of the pair including dashed boxes) by the number of additional $0$s required at the position of the bar for the sequence to become admissible."

### Discrepancy

The parenthetical remark equates two quantities that differ in general:

1. **The term's current accumulated $N_{\min}$ after Step 1** (`T.bar.minRank`), which equals the maximum over all barred-column steps $0 \le m \le K_b$ of the row count including dashed boxes at step $m$; and
2. **The number of rows of the pair at the barred-to-ordinary transition** (`transMinRank P_prev P_mid P_after1`), namely the total number of rows occupied at the boundary step (barred rows plus ordinary rows, counting dashed boxes deleted at the last barred step or first ordinary step).

Because dashed boxes are deleted after each step, `T.bar.minRank` can strictly exceed `transMinRank P_prev P_mid P_after1`. Adding the required number of extra `0`s (`linkingMinShift L R`) to `T.bar.minRank` rather than to `transMinRank P_prev P_mid P_after1` double-counts earlier rows that are no longer present when the extra purple rows are inserted in the fixed-$N$ diagram (cf. Figure 1, `main.tex:2154–2167`), causing valid summands to be assigned too large a rank threshold and omitted at intermediate $N$.

In the paper's worked example eq. (6.2) (`main.tex:1814`), the two quantities happened to agree (`T.bar.minRank = transMinRank = 2`), so the discrepancy did not manifest there.

### Formal counterexample

`Papers.arxiv_2507_22981.alg5_step4_shift_counterexample` (`Papers/arxiv_2507_22981/PairExamples.lean`, proved under standard Lean axioms) gives an explicit counterexample at $N = 3$ with:

- $P = (\overline{(1)}, (1, 1))$ ($N_{\min}(P) = 3$, corresponding to `(2, 2)` in $\mathrm{SU}(3)$),
- $R = (\overline{(2, 1)}, (1))$ ($N_{\min}(R) = 3$, corresponding to `(3, 1)` in $\mathrm{SU}(3)$), and
- $Q = (\overline{(2)}, (1))$ ($N_{\min}(Q) = 2$).

The theorem establishes all of the following simultaneously:

1. Every semitableau pair `T : PairPairTableau P R` ending at `Q` satisfies `4 ≤ T.bar.minRank + linkingMinShift L R`, so adding `linkingMinShift` to `T.bar.minRank` discards every candidate for `Q` at $N = 3$.
2. A valid semitableau pair producing `Q` at $N = 3$ satisfies `T.bar.minRank = 3`, `transMinRank P_prev P_mid P_after1 = 2`, linking sequence `([] | [1])`, and `linkingMinShift [] [1] = 1`, yielding repaired rank threshold `T.minRank = 3`.
3. `pairPairMultiplicity P R Q 3 = 1`, matching `Nat.card (LRTableau (P.toYoungDiagram 3) (fixedPairDiagram 3 3 Q) (R.toYoungDiagram 3)) = 1` (the `SU(3)` Littlewood–Richardson coefficient for `(2, 2) ⊗ (3, 1) → (4, 3, 1)`).

### Sharp repair

In `Papers/arxiv_2507_22981/PairMultiplication.lean`, `PairPairTableau.minRank` replaces the literal shift `T.bar.minRank + linkingMinShift` with

$$\max\bigl(T.\mathrm{bar}.\mathrm{minRank},\; \max\bigl(T.\mathrm{ord}.\mathrm{minRank},\; \mathrm{transMinRank}(P_{\mathrm{prev}}, P_{\mathrm{mid}}, P_{\mathrm{after1}}) + \mathrm{linkingMinShift}(L, R)\bigr)\bigr)$$

when both `R.barred` and `R.ordinary` are nonempty (and `max T.bar.minRank T.ord.minRank` otherwise). With this repair, the general-$N$ bijection `pairPairTableauFixedEquiv`, the Littlewood–Richardson multiplicity identity `pairPairMultiplicity_eq_natCard_lrTableau`, and the `GL(N)`, `SL(N)`, `U(N)`, and `SU(N)` decomposition theorems hold for every $N \ge \max(N_{\min}(P), N_{\min}(R))$.
