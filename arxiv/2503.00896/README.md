# Formalization of arXiv:2503.00896 — *A Self-Conjugate Partition Analog of $(t, t+1)$-Core Partitions with Distinct Parts*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Huan Xiong and Lihong Yang, *A Self-Conjugate Partition Analog of $(t, t+1)$-Core Partitions with Distinct Parts* ([arXiv:2503.00896](https://arxiv.org/abs/2503.00896))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2503.00896.lean` (`Papers.arxiv_2503_00896`)
- **Layer placement**: General self-conjugate Young diagram, main-diagonal hook, distinct-Durfee-part, and Ford–Mai–Sze core theory is placed in Layer 3 (`PaperLib.Combinatorics.Young.SelfConjugate` and `PaperLib/Combinatorics/Young` section `sec:self-conjugate-main-diagonal-hooks`); paper-specific formalizations live strictly in `Papers/arxiv-2503.00896/`.
- **Axioms & verification**: `0` errors, `0` warnings, `0` `sorry`s; standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), zero `megatheorem`s, and zero open conjectures.

## Formalization Notes

All differences from the source statements discovered in `main.tex` (*A
Self-Conjugate Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts*, Huan Xiong and
Lihong Yang) are documented below: (1) exact source location,
(2) mathematical explanation of the counterexample, (3) compiling Lean 4 counterexample satisfying
all remaining original hypotheses, and (4) sharp amended theorem(s).

Every result concerning the new class $\mathcal{DS}(t)$ (`Theorem 1.2`,
`Theorem 1.3`, `Theorem 2.1`, `Lemma 2.2`, `Lemma 2.3`,
`Theorem 2.4`, `Lemma 2.5`, `Lemma 3.1`–`Lemma 3.5`,
`Table 1`, `Table 2`) holds unconditionally without any statement
formalization notes.

---

### 1. Largest-size count at $t = 1$ in Amdeberhan's conjecture (`Theorem 1.1`, Part (4), lines 141–142 & 160)

1. **Source location**: `main.tex`, lines 141–142 (Theorem 1.1, Hypothesis: "Let $t \geq 1$ be a given positive integer") and line 160 (Part (4): "The number of such partitions with the largest size is $2$ if $t \equiv 1 \pmod{3}$ and $1$ otherwise.").
2. **Counterexample explanation**: At $t = 1$, we have $1 \ge 1$ and $1 \equiv 1 \pmod 3$, so the literal statement of Part (4) predicts that there are $2$ distinct-part $(1, 2)$-core partitions of largest size $\lfloor \frac{1}{3} \binom{2}{2} \rfloor = 0$. However, every $1$-core partition must be empty (no cell can have hook length $1$, so no cells can exist), meaning the empty partition $0 \vdash 0$ is the unique $(1, 2)$-core partition with distinct parts. Thus the number of largest-size distinct-part $(1, 2)$-core partitions is $1$, not $2$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2503.00896/Amdeberhan.lean`):
   - `Nat.Partition.amdeberhan_largest_count_one_counterexample` (proves `((distinctPairCoreSet 1).filter fun x ↦ x.1 = (1 + 1).choose 2 / 3).card = 1 ∧ 1 % 3 = 1`)
   - `Nat.Partition.not_amdeberhan_largest_count_literal` (counterexample to `∀ t : ℕ, 1 ≤ t → ((distinctPairCoreSet t).filter fun x ↦ x.1 = (t + 1).choose 2 / 3).card = if t % 3 = 1 then 2 else 1`)
4. **Sharp amended theorems** (`Papers/arxiv-2503.00896/Amdeberhan.lean`):
   - `Nat.Partition.card_largestSize_distinctPairCoreSet_of_two_le` (proves the source formula `if t % 3 = 1 then 2 else 1` under the sharp amended bound `ht : 2 ≤ t`)
   - `Nat.Partition.card_largestSize_distinctPairCoreSet` (exact formula for all `1 ≤ t`: `if t = 1 then 1 else if t % 3 = 1 then 2 else 1`).

## Source & Attribution

- **Title**: *A Self-Conjugate Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts*
- **Author(s)**: Huan Xiong, Lihong Yang
- **Copyright**: Copyright © 2025 Huan Xiong, Lihong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00896 (`arXiv:2503.00896v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Highlights & Architectural Design

1. **Reusable Layer 3 self-conjugate & Ford–Mai–Sze foundation (`PaperLib.Combinatorics.Young.SelfConjugate`)**:
   - Models self-conjugacy (`YoungDiagram.IsSelfConjugate`, `Nat.Partition.IsSelfConjugate`), main diagonal hooks (`YoungDiagram.mainDiagHook`, `YoungDiagram.mainDiagHooks`), the size identity (`YoungDiagram.card_eq_sum_mainDiagHooks`, `Nat.Partition.sum_mainDiagHooks_eq`), and the mutually inverse equivalences with odd positive integer finsets (`YoungDiagram.selfConjugateEquivOddFinset`, `Nat.Partition.selfConjugateEquivOddFinset`).
   - Proves the `HasDistinctDurfeeParts` spacing equivalence (`4 ≤ h₁ - h₂`) and the complete Ford–Mai–Sze characterization (`Theorem 2.1`) of self-conjugate $t$-core and $(s, t)$-core partitions on genuine `YoungDiagram` and `Nat.Partition` carriers via shifted integer $\beta$-numbers (`PaperLib.Combinatorics.Young.Abacus`).
2. **Complete Amdeberhan conjecture & $t = 1$ formalization note refutation (`Amdeberhan.lean`)**:
   - Proves all four parts of `Theorem 1.1` (Fibonacci enumeration and `(1.1)`, convolution/rational average size, largest size $\lfloor \binom{t+1}{2}/3 \rfloor$, and largest-size multiplicity) directly from Layer 1–3 $\beta$-set and core characterizations (`CorePartition`, `DoubledPartition`, `BetaSet`).
   - Exhibits and formalizes the $t = 1$ counterexample (`Nat.Partition.amdeberhan_largest_count_one_counterexample`, `Nat.Partition.not_amdeberhan_largest_count_literal`) showing that Part (4) yields count $1$ rather than $2$ at $t = 1 \equiv 1 \pmod 3$, and proves the amended statement for $t \ge 2$ (`Nat.Partition.card_largestSize_distinctPairCoreSet_of_two_le`) and exact count for all $t \ge 1$.
3. **Full formalization of $\mathcal{DS}(t)$ enumeration, generating series, and largest size (`Characterization.lean`, `GeneratingFunctions.lean`, `LargestLemmas.lean`, `LargestHookSets.lean`, `LargestSize.lean`)**:
   - Proves staircase degeneracy for self-conjugate distinct-part $(t, t+1)$-cores, `Lemma 2.3`, `Theorem 2.4`, all rows of `Table 1` ($1 \le t \le 7$), the $\psi_t$ and $\phi_t$ bijections, the coupled recurrences of `Lemma 2.5`, and all three generating series of `Theorem 1.2` in formal power series (`R⟦X⟧`, `K⟦X⟧`) and `PowerSeries.WithPiTopology`.
   - Proves all five structural lemmas (`Lemma 3.1`–`Lemma 3.5` including `Lemma 3.3`), constructs and verifies uniqueness of `optimalMaxHooks t`, proves all three floor formulas and uniqueness in `Theorem 1.3` (both verbatim over $\mathbb{Q}$ and with `ℕ`-subtraction guards at the Case (2) boundary $t \in \{8, 12\}$), and verifies all 24 rows of `Table 2` ($3 \le t \le 26$) plus all worked examples and figures.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, `Figure 1` & `(6,4,2,2,1,1)` example (lines 120–133, 168) | `PaperLib/.../SelfConjugate.lean`, `Characterization.lean` | `YoungDiagram.exists_isSelfConjugate_six_four_two_two_one_one`, `Nat.Partition.exists_isDS_six_four_two_two_one_one` |
| Sec. 1, `Theorem 1.1` Parts (1)–(4) & `(1.1)` (lines 141–162) | `Amdeberhan.lean` | `Nat.Partition.card_distinctPairCoreSet`, `PowerSeries.mk_fib_succ_eq_inv`, `Nat.Partition.sum_card_distinctPairCoreSet`, `Nat.Partition.avg_card_distinctPairCoreSet`, `Nat.Partition.le_largestSize_distinctPairCoreSet`, `Nat.Partition.exists_largestSize_distinctPairCoreSet`, `Nat.Partition.amdeberhan_largest_count_one_counterexample`, `Nat.Partition.not_amdeberhan_largest_count_literal`, `Nat.Partition.card_largestSize_distinctPairCoreSet_of_two_le`, `Nat.Partition.card_largestSize_distinctPairCoreSet` |
| Sec. 1, Staircase degeneracy remark (line 164) | `Characterization.lean` | `YoungDiagram.isSelfConjugate_and_isStrictPartition_iff_exists_staircase`, `YoungDiagram.isPairCore_succ_staircase_iff`, `Nat.Partition.isSelfConjugate_isPairCore_succ_distincts_iff` |
| Sec. 1, Definition of $\mathcal{DS}(t)$ & `Table 1` ($1 \le t \le 7$, lines 165–204) | `PaperLib/.../SelfConjugate.lean`, `Characterization.lean` | `YoungDiagram.HasDistinctDurfeeParts`, `YoungDiagram.IsDS`, `Nat.Partition.IsDS`, `YoungDiagram.dsHookSets_one`..`dsHookSets_seven`, `Nat.Partition.dsCount_one`..`dsCount_seven` |
| Sec. 1, $(5,3,2,1,1)$ example & $d(\lambda)$ (lines 268–271) | `Characterization.lean`, `LargestLemmas.lean` | `YoungDiagram.mainDiagDiff`, `Nat.Partition.exists_isDS_five_three_two_one_one` |
| Sec. 2, `Theorem 2.1` (Ford–Mai–Sze, lines 369–375) | `PaperLib/.../SelfConjugate.lean`, `Characterization.lean` | `YoungDiagram.IsSelfConjugate.isCore_iff_mainDiagHooks`, `Nat.Partition.IsSelfConjugate.isCore_iff_mainDiagHooks`, `Nat.Partition.IsSelfConjugate.isPairCore_iff_mainDiagHooks_modEq` |
| Sec. 2, `Lemma 2.2` (lines 379–381) | `PaperLib/.../SelfConjugate.lean`, `Characterization.lean` | `YoungDiagram.card_eq_sum_mainDiagHooks`, `Nat.Partition.sum_mainDiagHooks_eq`, `Nat.Partition.sum_parts_eq_sum_mainDiagHooks` |
| Sec. 2, `Lemma 2.3`, $\mathrm{Q}_t$, `Theorem 2.4` (lines 386–406) | `Characterization.lean` | `YoungDiagram.IsDS.le_two_mul_sub_one`, `Nat.Partition.IsDS.le_two_mul_sub_one`, `YoungDiagram.qSet`, `YoungDiagram.qSet_twelve_eq`, `YoungDiagram.isDS_iff_mainDiagHooks`, `Nat.Partition.isDS_iff_mainDiagHooks`, `YoungDiagram.IsDSHookSet`, `YoungDiagram.isDS_ofMainDiagHooks_iff` |
| Sec. 2, `Lemma 2.5` (`(2.2)`–`(2.4)`), $\psi_t, \phi_t$, `Figures 2–3` (lines 411–579) | `GeneratingFunctions.lean` | `YoungDiagram.dsPsiHookEquiv`, `YoungDiagram.dsPhiHookEquiv`, `Nat.Partition.dsPsiEquiv`, `Nat.Partition.dsPhiEquiv`, `YoungDiagram.witness_dsPsiHookEquiv_eight`, `YoungDiagram.witness_dsPhiHookEquiv_ten`, `Nat.Partition.dsCount_recurrence`, `Nat.Partition.dsHookCountSum_recurrence`, `Nat.Partition.dsSizeSum_recurrence` |
| Sec. 2, `Theorem 1.2` (`(1.2)`–`(1.4)`, `(2.5)`, `(2.6)`, lines 208–230 & 583–615) | `GeneratingFunctions.lean` | `PowerSeries.dsCountSeries_eq_invOfUnit`, `PowerSeries.dsCountSeries_eq_inv`, `PowerSeries.dsHookCountSumSeries_eq_geq`, `PowerSeries.dsHookCountSumSeries_eq`, `PowerSeries.dsSizeSumSeries_eq_heq`, `PowerSeries.dsSizeSumSeries_eq`, `PowerSeries.hasSum_monomial_dsCountSeries`, `PowerSeries.hasSum_monomial_dsHookCountSumSeries`, `PowerSeries.hasSum_monomial_dsSizeSumSeries` |
| Sec. 3, `Lemma 3.1`, $\mathrm{Q}_t^l, \mathrm{Q}_t^r$, `Figure 4` (lines 624–691) | `Characterization.lean`, `LargestLemmas.lean` | `YoungDiagram.mem_and_notMem_of_largest_dsHookSets`, `Nat.Partition.mainDiagHooks_of_largest_ge_three`, `YoungDiagram.qLeft`, `YoungDiagram.qRight`, `YoungDiagram.qSet_eq_qLeft_union_qRight`, `YoungDiagram.disjoint_qLeft_qRight`, `YoungDiagram.card_qLeft_even`, `YoungDiagram.card_qLeft_odd` |
| Sec. 3, `Lemma 3.2`, `Lemma 3.3`, `Lemma 3.4`, `Lemma 3.5` (lines 696–837) | `LargestLemmas.lean` | `Nat.Partition.mainDiagDiff_bounds_of_largest`, `Nat.Partition.two_mul_add_four_sub_mem_of_largest`, `Nat.Partition.mainDiagDiff_eq_six_of_lt_of_largest`, `YoungDiagram.IsMainDiagDiffSplit`, `Nat.Partition.existsUnique_isMainDiagDiffSplit_of_largest`, `Nat.Partition.largest_transition_bounds` |
| Sec. 3, `Theorem 1.3`, `Table 2` ($3 \le t \le 26$), `Figures 5–7` (lines 238–257, 274–354, 840–1183) | `LargestHookSets.lean`, `LargestSize.lean` | `YoungDiagram.optimalSplitParams`, `YoungDiagram.optimalMaxHooks`, `YoungDiagram.existsUnique_largest_dsHookSets`, `Nat.Partition.dsLargestSize_of_three_le_le_five`, `Nat.Partition.dsLargestSize_case_one`, `Nat.Partition.dsLargestSize_case_two`, `Nat.Partition.dsLargestSize_case_three`, `Nat.Partition.card_filter_dsLargestSize_eq_one`, `Nat.Partition.existsUnique_dsLargestSize`, `Nat.Partition.largestSize_theorem`, `Nat.Partition.tableLar_three_to_twentySix`, `Nat.Partition.figLar1_witness`..`figLar3_witness` |

## Module Breakdown

| Layer / Module | Lines |
|:--- | ---: |
| Layer 3: `PaperLib/Combinatorics/Young/SelfConjugate.lean` | 869 |
| Layer 4: `Papers/arxiv-2503.00896/Amdeberhan.lean` | 1,481 |
| Layer 4: `Papers/arxiv-2503.00896/Characterization.lean` | 997 |
| Layer 4: `Papers/arxiv-2503.00896/GeneratingFunctions.lean` | 983 |
| Layer 4: `Papers/arxiv-2503.00896/LargestLemmas.lean` | 1,471 |
| Layer 4: `Papers/arxiv-2503.00896/LargestHookSets.lean` | 835 |
| Layer 4: `Papers/arxiv-2503.00896/LargestSize.lean` | 712 |
| Layer 4: `Papers/arxiv-2503.00896.lean` | 118 |
| **Total (Layer 4 only / Layers 3 + 4)** | **6,597 / 7,466** |
