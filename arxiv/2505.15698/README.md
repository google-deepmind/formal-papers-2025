# An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed BWT

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ahsan Sanaullah, Degui Zhi, and Shaojie Zhang, *"An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed BWT"* (`arXiv:2505.15698`).

All definitions, Lemmas 1–7, `OptBWTRL`, balanced `sa_lcp`-interval extension (`O(r_P)` and `O(t_RS)`), long `sa_lcp`-interval advancement, the full long LEM query algorithms (with and without matching statistics), dynamic-dictionary certificates, matching-statistics composition corollaries, intended-domain non-vacuity witnesses, and formalization-note counterexamples are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `native_decide`, and zero megatheorem axioms. All declarations live in `namespace Papers.arxiv_2505_15698`.

## Source & Attribution

- **Title**: *An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed BWT*
- **Author(s)**: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang
- **Copyright**: \Copyright{Ahsan Sanaullah, Degui Zhi, and Shaojie Zhang}
- **Source**: https://arxiv.org/abs/2505.15698 (`arXiv:2505.15698v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream string-indexing and dynamic-dictionary definitions rather than duplicating them:

- `Cslib.Algorithms.Lean.SuffixArray`: `suffixArray`, `rankArray`, `lcpArray`, `search`, `search_spec` (bridged to `SaLcpInterval.Valid.search_eq`)
- `Cslib.Algorithms.Lean.BurrowsWheeler`: `bwtMatrix`, `bwtLast`, `lfMap`
- `CslibFrontier.Foundations.Data.List.CommonPrefix`: `List.lcpLen`, `List.le_lcpLen_iff`, `List.lcpLen_comm`
- `CslibFrontier.DataStructure.Dictionary.Dynamic.Spec`: `Dynamic.Op`, `Dynamic.step`, `Dynamic.valid`, `Dynamic.spec`, `Dynamic.card_dom_run_empty_le`, `StateTransitionSpec.run`, `StateTransitionSpec.ValidHistory`

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2505_15698` | Root re-export umbrella for all submodules |
| `Papers.arxiv_2505_15698.Basic` | Sentinel-terminated texts, `SA`/`ISA`/`LCP`/`PLCP`/`φ`/`φ⁻¹`, BWT runs, `MatchingStats`, `IsExactMatch`, `IsMEM`, `IsLEM`, `IsLongLEM` |
| `Papers.arxiv_2505_15698.MoveDS` | Disjoint interval sequences, constructive interval balancing (`d ≥ 2`), `MoveDS`, `AugmentedMoveDS` |
| `Papers.arxiv_2505_15698.PLCPMove` | Section 3.1 Lemmas 1–7, `F(I_{φ, PLCP})` (`phiPlcpMoveDS`), `F(I_{φ⁻¹, PLCP})` (`phiInvPlcpMoveDS`), `I_{LF}` (`lfIntervalSeq`) |
| `Papers.arxiv_2505_15698.OptBWTRL` | Section 3.1.2 `OptBWTRL` (`wordSpace ≤ 40 * numRuns T`), `O(k)` `buildND`/`buildPD`, run-boundary alignments |
| `Papers.arxiv_2505_15698.SaLcpInterval` | Sections 3.2 & 3.2.1 13-tuple `SaLcpInterval`, sharp run bound `r_P ≤ 2 * nonMatchCount + 1`, `O(r_P)` `extendSaLcpByRuns` |
| `Papers.arxiv_2505_15698.RankSelect` | Section 3.2.1 `RankSelectDS` interface + constructive `ofArray`, `O(t_RS)` `extendSaLcpWithRankSelect` |
| `Papers.arxiv_2505_15698.LongLEMCore` | `AugMatchingStats`, `leftExt`/`lemOfActive` bijections, `longLEMCount`/`occStartAt`/`occEndAt`, `diagKey`, `DictInvOn`, `dictInvOn_shift_left`, capacity bound `< occ` |
| `Papers.arxiv_2505_15698.LongLEMOutput` | Phase 1 `outputMatchesUp`, `outputMatchesDown`, `outputMiddleIntervals`, `outputLongLEMsAt`, `outputAllAtZero` |
| `Papers.arxiv_2505_15698.LongLEMExpand` | Phase 2 `expandUp`, `expandDown`, `expandSaLcpInterval` |
| `Papers.arxiv_2505_15698.LongLEM` | `advanceLongSaLcp`, `queryLongLEMs` (correctness + `Dynamic.spec` + expected/parametric time + space), `queryLongLEMsWithoutMS`, MS-composition corollaries |
| `Papers.arxiv_2505_15698.Witnesses` | Intended-domain joint non-vacuity witness (`joint_nonvacuity_witness`) and concrete Case-1 counterexamples |

## Formalized Results

All array and string indices in Lean are `0`-based (`0, …, n - 1` for `T` and `0, …, m - 1` for `P`), corresponding uniformly to the paper's `1`-based indexing (`1, …, n` and `1, …, m`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2505_15698` |
| :--- | :--- |
| §2.1 BWT, `SA`, `ISA`, `LCP`, `PLCP`, `φ`, `φ⁻¹`, RLBWT (`main.tex:117-120`) | `IsSentinelTerminated`, `sentinelChar`, `saVal`, `isaVal`, `lcpVal`, `plcpVal`, `phi`, `phiInv`, `runHeads`, `runTails`, `numRuns` |
| §2.2 Disjoint interval sequences & balanced move data structure (`main.tex:130-149`) | `DisjointIntervalSeq`, `DisjointIntervalSeq.balance`, `DisjointIntervalSeq.balance_spec`, `MoveDS`, `MoveDS.moveQuery_correct`, `MoveDS.moveQuery_steps_lt`, `MoveDS.wordSpace_two_le`, `AugmentedMoveDS` |
| §2.3 Matching statistics (`main.tex:151-158`) | `MatchingStats`, `MatchingStats.ofText` |
| §2.4 MEMs, LEMs, long LEMs, MEM ⊆ LEM (`main.tex:159-163, 295`) | `IsExactMatch`, `IsMEM`, `IsLEM`, `IsLongLEM`, `IsMEM.isLEM`, `IsMEM.isLongLEM`, `joint_nonvacuity_witness` |
| Lemma 1 (`\label{lcp_blocks_lemma}`, `main.tex:178-183`) | `lcp_isa_eq_sub_of_mem_pPlus_interval` |
| Lemma 2 (`main.tex:186-191`) | `plcp_eq_sub_of_mem_pPlus_interval` |
| Lemma 3 (`\label{philemma}`, `main.tex:195-207`) | `phi_properties`, `phi_eq_add_of_mem_pPlus_interval`, `pPlus_zero_eq_zero` |
| Lemma 4 (`\label{phifunclemma}`, `main.tex:211-218`) | `phiIntervalSeq`, `phiIntervalSeq_represents` |
| Lemma 5 (`\label{plcpabovelemmadatastructure}`, `main.tex:221-226`) | `phiMoveDS`, `phiPlcpMoveDS`, `phiPlcpMoveDS_spec` |
| Lemma 6 (`\label{PLCPBelowLemma}`, `main.tex:230-235`) | `plcp_phiInv_eq_sub_of_refinement`, `plcp_phiInv_sub_eq_of_refinement` |
| Lemma 7 (`\label{plcpbelowmovedatastructure}`, `main.tex:239-244`) | `phiInvIntervalSeq`, `phiInvIntervalSeq_represents`, `phiInvPlcpMoveDS`, `phiInvPlcpMoveDS_spec` |
| §3.1.2 `OptBWTRL` (`main.tex:246-256`) | `buildND`, `isValidND_buildND`, `buildPD`, `isValidPD_buildPD`, `OptBWTRL`, `buildOptBWTRL`, `OptBWTRL.wordSpace_le`, `OptBWTRL.evalExtra_phiDS_eq`, `OptBWTRL.evalExtra_phiInvDS_eq` |
| §3.2 Augmented matching statistics & balanced `sa_lcp`-interval (`main.tex:259-263`) | `AugMatchingStats`, `AugMatchingStats.ofMatchingStats`, `SaLcpInterval`, `SaLcpInterval.Valid`, `SaLcpInterval.Valid.search_eq`, `SaLcpInterval.emptyString`, `SaLcpInterval.valid_emptyString` |
| §3.2.1 Balanced `sa_lcp`-interval extension in `O(r_P)` (`main.tex:265-272`) | `findFirstCharND`, `findLastCharPD`, `buildExtendedSaLcp`, `buildExtendedSaLcp_spec`, `extendSaLcpByRuns`, `extendSaLcpByRuns_spec`, `runsInIntervalRange_eq_bwtRunsInRange`, `runsInIntervalRange_le_two_mul_nonMatch_add_one` |
| §3.2.1 Balanced `sa_lcp`-interval extension in `O(log log_w σ)` (`main.tex:265-272`) | `RankSelectDS`, `RankSelectDS.ofArray`, `firstCharRS`, `lastCharRS`, `extendSaLcpWithRankSelect`, `extendSaLcpWithRankSelect_spec` |
| §3.2.2 Diagonal dictionary & Phase 1 output (`main.tex:274-279`) | `diagKey`, `DictInvOn`, `dictInvOn_shift_left`, `card_dom_lt_longLEMCount_of_dictInvOn`, `outputMatchesUp_spec`, `outputMatchesDown_spec`, `outputMiddleIntervals_spec`, `outputLongLEMsAt_spec`, `outputAllAtZero_spec` |
| §3.2.2 Phase 2 PLCP expansion & full advancement (`main.tex:281-286`) | `expandUp_spec`, `expandDown_spec`, `expandSaLcpInterval_spec`, `advanceLongSaLcp`, `advanceLongSaLcp_spec` |
| §3.3 & §4 Long LEM query with MS: correctness, `O(m + occ)` expected, `O(m + occ * t_dict)` deterministic, `O(r + occ)` space (`main.tex:100-104, 287-288, 291, 297`) | `queryLongLEMs`, `queryLongLEMs_correct`, `queryLongLEMs_complexity`, `queryLongLEMs_expected_time`, `queryLongLEMs_parametric_time`, `sum_occStartAt_eq_longLEMCount`, `sum_occEndAt_eq_longLEMCount` |
| §3.3 & §4 Direct long LEM query without MS in `O(m L log log_w σ + occ)` (`main.tex:288, 291`) | `extendIntervalRS`, `extendIntervalRS_spec`, `queryLongLEMsWithoutMS`, `queryLongLEMsWithoutMS_correct`, `queryLongLEMsWithoutMS_complexity` |
| §1 & §3.3 Uncompressed `O(m + occ)` & block-tree `O(m log(n/δ) + occ)` corollaries (`main.tex:105-109, 288, 297`) | `queryLongLEMs_with_ms_oracle`, `queryLongLEMs_uncompressed_linear`, `queryLongLEMs_block_tree` |
| Non-vacuity & strict long-LEM vs. MEM separation (`main.tex:295`) | `joint_nonvacuity_witness` |

## Formalization Notes

During formal verification of `arXiv:2505.15698`, two edge-case details in Section 3.2.2 (`main.tex`) required slight sharpening to make the algorithm and per-step bound hold unconditionally; both are accompanied by concrete kernel-checked counterexamples in `Papers/arxiv_2505_15698/Witnesses.lean` and do not affect the paper's overall `O(m + occ)` query complexity or `O(r + occ)` space complexity:

1. **Empty extension fallback condition (`main.tex:281-283`, `arXiv:2505.15698`).**
   Section 3.2.2 splits Phase 2 according to whether the balanced `sa_lcp`-interval of $P[f+1, f+\mathcal{L}]$ is empty or nonempty, invoking the $MS[f].len = \mathcal{L}$ singleton initialization only when $P[f+1, f+\mathcal{L}]$ is empty and otherwise assuming that extending $P[f+1, f+\mathcal{L}]$ by $P[f]$ yields a nonempty interval for $P[f, f+\mathcal{L}]$. In fact, $P[f+1, f+\mathcal{L}]$ can occur in $T$ while $P[f, f+\mathcal{L}]$ does not occur in $T$, yet $P[f, f+\mathcal{L}-1]$ still occurs with $MS[f].len = \mathcal{L}$.
   - **Concrete counterexample:** `Papers.arxiv_2505_15698.counterexample_empty_extension_fallback` on $T = [1, 2, 4, 2, 3, 0]$ (`"abxbc$"`), $P = [1, 2, 3]$ (`"abc"`), $\mathcal{L} = 2$, $f = 0$: $P[1..3) = [2, 3]$ occurs at $T[3..5)$, $P[0..3) = [1, 2, 3]$ has no occurrence in $T$, yet $P[0..2) = [1, 2]$ occurs at $T[0..2)$ with $MS[0].len = 2 = \mathcal{L}$, yielding the $2$-long LEM $(0, 0, 2)$.
   - **Repair:** Trigger the $MS[f].len = \mathcal{L}$ fallback whenever the extended interval for $P[f, f+\mathcal{L}]$ is empty (either because the previous interval was empty or because `extendSaLcpByRuns` returned `none`, in which case Phase 1 has already emptied the dictionary). Verified in `Papers.arxiv_2505_15698.advanceLongSaLcp_spec` and `Papers.arxiv_2505_15698.queryLongLEMs_correct`.

2. **Additive $+1$ in the per-step BWT-run bound (`main.tex:279, 285`, `arXiv:2505.15698`).**
   Section 3.2.2 bounds the number of BWT runs intersecting the SA-interval of $P[f+1, f+\mathcal{L}]$ by $r_{P[f+1, f+\mathcal{L}]} = O(occ_{start, f+1})$ (`main.tex:279`) and $r_{P[f+1, f+\mathcal{L}]} = O(occ_{end, f+\mathcal{L}-1})$ (`main.tex:285`). When every occurrence of $P[f+1, f+\mathcal{L}]$ in $T$ is preceded by $P[f]$ (a single BWT run of character $P[f]$), one has $r_{P[f+1, f+\mathcal{L}]} = 1$ while both $occ_{start, f+1} = 0$ and $occ_{end, f+\mathcal{L}-1} = 0$, so no purely multiplicative constant $C$ satisfies $r_P \le C \cdot occ_{start, f+1}$ or $r_P \le C \cdot occ_{end, f+\mathcal{L}-1}$.
   - **Concrete counterexample:** `Papers.arxiv_2505_15698.counterexample_run_bound_zero_occ_start` on $T = [1, 2, 3, 0]$ (`"abc$"`), $P = [1, 2, 3]$ (`"abc"`), $\mathcal{L} = 2$, $f = 0$, proving `bwtRunsInRange T r r = 1`, `occStartAt P T 2 1 = 0`, `occEndAt P T 2 2 = 0`, and therefore `∀ C, ¬ (bwtRunsInRange T r r ≤ C * occStartAt P T 2 1)` and `∀ C, ¬ (bwtRunsInRange T r r ≤ C * occEndAt P T 2 2)`.
   - **Sharp repair:** Every run of $P[f]$ after the first is preceded by a distinct run of characters $\neq P[f]$, giving the exact bound $r_{P[f+1, f+\mathcal{L}]} \le 2 \cdot occ_{start, f+1} + 1$ (`Papers.arxiv_2505_15698.runsInIntervalRange_le_two_mul_nonMatch_add_one`). Summing the additive $+1$ over the $m$ iterations contributes $O(m)$, preserving the overall $O(m + occ)$ bound (`Papers.arxiv_2505_15698.queryLongLEMs_complexity`).
