# Formalization of *Greedy Gossiping* (`arXiv:2506.17804v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Kada K. Williams
- **Title**: *Greedy Gossiping*
- **Source**: `arXiv:2506.17804v1` (`https://arxiv.org/abs/2506.17804`)

## Scope

Every definition, construction, lemma, theorem, and proof from Sections 1–3 of `arXiv:2506.17804v1`
is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with four minor intermediate typographical discrepancies in Sections 2.1 and 2.4–2.5 documented
with witnesses and repairs in `## Formalization Notes`. No external
`megatheorem` axioms are used. The open problem in Section 3 (Conjecture 8) is defined as the
canonical universal `Prop` predicate `SimpleGraph.ConferenceGreedyGossipConjecture` in
`PaperLib/Combinatorics/SimpleGraph/TemporalGossip.lean`, with unconditional $m = 0, 1$ base
cases, the greedy $2$-uniform star-schedule optimality theorem for $0 \le m \le 2n - 5$ proved
unconditionally in `Papers/arxiv_2506_17804/MainTheorem.lean`
(`conferenceGreedyGossip_two_of_le_two_mul_sub_five`), and its general universal and existential
conditional consequences recorded in `confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture` and
`exists_greedy_confCallSeq_of_conjecture`.

## Module Map

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/SimpleGraph/TemporalGossip.lean` | Canonical 2-person and $k$-person temporal gossip dynamics (`SimpleGraph.gossipStep`, `SimpleGraph.gossipState`, `SimpleGraph.hearersOf`, `SimpleGraph.hearersCard`, `SimpleGraph.knownCard`, `SimpleGraph.totalGossip`), temporal walk characterization (`SimpleGraph.HasTemporalWalk`, `SimpleGraph.mem_gossipState_iff_hasTemporalWalk`), time-reversal duality (`SimpleGraph.hearersCard_reverse`, `SimpleGraph.knownCard_reverse`, `SimpleGraph.totalGossip_reverse`), disjoint adjacent swap invariance (`SimpleGraph.DisjointSwapEquiv`), greedy schedule existence (`SimpleGraph.exists_isGreedyConfStep`, `SimpleGraph.exists_isGreedyConfCallSeq`), and Conjecture 8 (`SimpleGraph.ConferenceGreedyGossipConjecture`). | Sections 1, 2.1, 2.2, 2.3, 2.5, and 3 (`main.tex:29-45, 55-56, 76-92, 111-125, 155-162`) |
| `Papers/arxiv_2506_17804/Defs.lean` | Valid call schedules (`IsValidCallSeq`), connected components and edge counts (`compMap`, `components`, `edgesIn`), per-call gossip gain (`stepGossipGain`), and Section 2.2 **Lemma 2** (`stepGossipGain_le_length_add_two`, `stepGossipGain_prefix_le`, `totalGossip_le_add_sum_Icc`). | Section 2.2 (`main.tex:63-74`) |
| `Papers/arxiv_2506_17804/StarSchedule.lean` | Section 2.1 star call schedule (`firstPhaseCalls`, `secondPhaseCalls`, `starCallPool`, `starCallSeq`), exact state characterization (`gossipState_starCallSeq_of_le_sub_one`, `gossipState_starCallSeq_of_ge_sub_one`), closed-form optimal gossip count (`optimalGossipCount`), exact evaluation (`totalGossip_starCallSeq`), redundancy witness (`secondPhaseCalls_printed_last_redundant`), and **Theorem 1** for $0 \le m \le n - 1$ (`totalGossip_le_starCallSeq_of_le_sub_one`). | Section 2.1 (`main.tex:55-62`) and Section 2.2 (`main.tex:63-74`) |
| `Papers/arxiv_2506_17804/SelfGossip.lean` | Section 2.3 Part 1 self-gossip cycle predicate (`HearsOwnGossip`), prefix/suffix split characterization (`hearsOwnGossip_of_split`, `hearsOwnGossip_iff_exists_split`), time-reversal invariance (`hearsOwnGossip_reverse_iff`), and disjoint swap invariance (`DisjointSwapEquiv.hearsOwnGossip_iff`). | Section 2.3 (`main.tex:76-80`) |
| `Papers/arxiv_2506_17804/NoSelfGossip.lean` | Section 2.3 Part 2 **Lemma 3** Baker–Shostak reduction (`SimulatesWithout`, `exists_simulatesWithout_of_hearsOwnGossip`), subtype lifting (`exists_subtype_callSeq_of_hearsOwnGossip`), and minimal counterexample reduction (`exists_smaller_counterexample_of_hearsOwnGossip`). | Section 2.3 (`main.tex:77-91`) |
| `Papers/arxiv_2506_17804/CountingBound.lean` | Section 2.4 per-vertex call counts (`passesGossipOf`, `informsVertex`, `passingCalls`, `informingCalls`, `incidentCalls`, `incidentCallsCard`, `unrelatedCalls`, `unrelatedCallsCard`), **Lemma 4** (`hearersCard_add_knownCard_add_unrelated_le`, `hearersCard_add_knownCard_le`), double counting (`sum_incidentCallsCard_eq_two_mul_length`, `two_mul_totalGossip_le`), formalization notes witness (`section24_printed_identity_counterexample`), and resolution of $n - 1 \le m \le 2n - 6$ (`totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six`). | Section 2.4 (`main.tex:93-110`) |
| `Papers/arxiv_2506_17804/TreeComponents.lean` | Section 2.5 Part 1 permutation invariance of `compMap`, `components`, and `edgesIn`, component partition sums (`sum_card_components_eq_card_univ`, `sum_edgesIn_components_le_length`, `card_univ_le_length_add_card_components`), tree components (`treeComponents`, `two_le_card_treeComponents`), and tree splitting/merging (`tree_split_of_concat`, `tree_unchanged_of_concat`, `tree_merge_of_concat`). | Section 2.5 (`main.tex:119-121`) |
| `Papers/arxiv_2506_17804/Lemma5.lean` | Section 2.5 Part 2 disjoint call swap helpers (`disjointSwapEquiv_push_right`, `disjointSwapEquiv_pull_left`), suffix connectivity (`SuffixConnectedFrom`), repaired **Lemma 5** (`exists_disjointSwapEquiv_isolated_or_suffix_connected`), formalization notes witness (`lemma5_literal_printed_counterexample`), and deduction (`exists_hearersCard_le_or_knownCard_le_sub_two`). | Section 2.5 (`main.tex:113-125`) |
| `Papers/arxiv_2506_17804/FirstFinalCalls.lean` | Section 2.5 Part 3 first/final calls (`IsFirstCallOf`, `IsFinalCallOf`), mutual first/final calls (`IsMutualFirstCall`, `IsMutualFinalCall`, `mutualFirstCalls`, `mutualFinalCalls`), miscellaneous calls (`miscCalls`, `miscEdgeList`), **Lemma 6** (`not_mem_hearersOf_of_firstCall_lt`, `hearersCard_lt_card_of_firstCall_lt`, `isMutualFirstCall_of_hearersCard_eq_card`, `isMutualFinalCall_of_knownCard_eq_card`, `hearersCard_eq_of_isMutualFirstCall`, `knownCard_eq_of_isMutualFinalCall`), and **Lemma 7** (`one_le_unrelatedCallsCard_of_no_misc_isolated`). | Section 2.5 (`main.tex:127-144`) |
| `Papers/arxiv_2506_17804/Subcase2nSub5.lean` | Section 2.5 Part 4 parity and double-counting resolution of $m = 2n - 5$ (`optimalGossipCount_two_mul_sub_five`, `totalGossip_le_optimalGossipCount_of_eq_two_mul_sub_five`), exact sum identity (`section25_sum_identity`), and formalization notes witness (`section25_printed_sum_counterexample`). | Section 2.5 (`main.tex:123-153`) |
| `Papers/arxiv_2506_17804/MainTheorem.lean` | **Theorem 1** (`totalGossip_le_optimalGossipCount`, `totalGossip_le_totalGossip_starCallSeq`, `isGreedyCallSeq_starCallSeq` on $0 \le m \le 2n - 3$, `exists_greedy_callSeq_maximizing_totalGossip`) and Section 3 $k = 2$ hypergraph conference call bridge (`isUniformCallSeq_two_map_toFinset_iff`, `isGreedyConfCallSeq_two_map_toFinset_iff`, `conferenceGreedyGossip_two_of_le_two_mul_sub_five`, `confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture`, `exists_greedy_confCallSeq_of_conjecture`). | Abstract (`main.tex:32`), Section 1 (`main.tex:43-45`), Section 2.5 (`main.tex:153`), and Section 3 (`main.tex:155-162`) |

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Theorem 1 (`main.tex:32, 43-45, 153`) | `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount`, `Papers.arxiv_2506_17804.totalGossip_le_totalGossip_starCallSeq`, `Papers.arxiv_2506_17804.isGreedyCallSeq_starCallSeq`, `Papers.arxiv_2506_17804.exists_greedy_callSeq_maximizing_totalGossip` | Finite vertex type `V` with `[Fintype V] [DecidableEq V]`, `Fintype.card V = n`, call count `m ≤ 2 * n - 5` (with `2 ≤ n` when comparing against `starCallSeq n m`; `m ≤ 2 * n - 3` for `isGreedyCallSeq_starCallSeq`), and valid call schedule `calls : List (Sym2 V)` of length `m` (`IsValidCallSeq calls`). | Total gossip knowledge `totalGossip calls` is at most `optimalGossipCount n m = totalGossip (starCallSeq n m)`, where `starCallSeq n m` is a valid greedy call sequence (`IsGreedyCallSeq (starCallSeq n m)` for all $0 \le m \le 2n - 3$, reaching $n^2$ at $m = 2n - 3$). | `SimpleGraph.totalGossip`, `Papers.arxiv_2506_17804.IsValidCallSeq`, `Papers.arxiv_2506_17804.optimalGossipCount`, `Papers.arxiv_2506_17804.starCallSeq`, `Papers.arxiv_2506_17804.IsGreedyCallSeq` | Jointly inhabited for all $n \ge 3$ and $0 \le m \le 2n - 5$ by `starCallSeq n m`; natural subtraction `2 * n - 5` matches $0 \le m \le 2n - 5$; proved unconditionally under standard Lean axioms. | `FAITHFUL` |
| Section 2.1 Star Call Sequence Evaluation (`main.tex:55-62`) | `Papers.arxiv_2506_17804.starCallSeq`, `Papers.arxiv_2506_17804.optimalGossipCount`, `Papers.arxiv_2506_17804.totalGossip_starCallSeq`, `Papers.arxiv_2506_17804.gossipState_starCallSeq_of_le_sub_one`, `Papers.arxiv_2506_17804.gossipState_starCallSeq_of_ge_sub_one`, `Papers.arxiv_2506_17804.secondPhaseCalls_printed_last_redundant` | Number of dons `n ≥ 2` and number of calls `m ≤ 2 * n - 3`. | The first $m$ calls of the two-phase star schedule (`firstPhaseCalls n ++ secondPhaseCalls n`) achieve total gossip count `optimalGossipCount n m`, matching both piecewise branches $n + \sum_{t=1}^m (t + 1)$ ($0 \le m \le n - 1$) and $n^2 - \sum_{j=1}^{m'-1} j$ ($m = 2n - 2 - m'$, $1 \le m' \le n - 1$); `secondPhaseCalls` uses the $n - 2$ second-phase calls of Theorem 1 (`main.tex:44-45`) rather than the redundant $1 \le t \le n - 1$ range printed in `main.tex:57` (`## Formalization Notes` Item 4). | `SimpleGraph.totalGossip`, `Papers.arxiv_2506_17804.firstPhaseCalls`, `Papers.arxiv_2506_17804.secondPhaseCalls`, `Papers.arxiv_2506_17804.starCallPool`, `Papers.arxiv_2506_17804.starCallSeq`, `Papers.arxiv_2506_17804.optimalGossipCount` | Verified on concrete `Fin n` carrier (`2 ≤ n`, `m ≤ 2 * n - 3`); both piecewise branches agree at $m = n - 1$; witnesses zero gain for the extra $t = n - 1$ call in `secondPhaseCalls_printed_last_redundant`. | `REPAIRED (with witness in ## Formalization Notes)` |
| Lemma 2 (`main.tex:65-74`) | `Papers.arxiv_2506_17804.stepGossipGain_le_length_add_two`, `Papers.arxiv_2506_17804.stepGossipGain_prefix_le`, `Papers.arxiv_2506_17804.totalGossip_le_add_sum_Icc`, `Papers.arxiv_2506_17804.totalGossip_le_starCallSeq_of_le_sub_one` | Any finite vertex type `V` with `[DecidableEq V]`, call sequence `calls : List (Sym2 V)`, and step index $t$ (or prefix `calls` and next call `e`). | The new gossip overheard in call $t$ (0-indexed) is at most $t + 2$ (`stepGossipGain (gossipState (calls.take t)) calls[t] ≤ t + 2`), and after $m$ calls total gossip satisfies $N \le n + \sum_{t=1}^m (t + 1)$. | `Papers.arxiv_2506_17804.compMap`, `Papers.arxiv_2506_17804.edgesIn`, `Papers.arxiv_2506_17804.stepGossipGain`, `SimpleGraph.gossipState`, `SimpleGraph.totalGossip` | Proved via connected-component containment `gossipState calls v ⊆ compMap calls v` and spanning-tree bound `(compMap calls x).card + (compMap calls y).card ≤ calls.length + 2`. | `GENERALIZES` |
| Lemma 3 (`main.tex:77-91`) | `Papers.arxiv_2506_17804.HearsOwnGossip`, `Papers.arxiv_2506_17804.SimulatesWithout`, `Papers.arxiv_2506_17804.exists_simulatesWithout_of_hearsOwnGossip`, `Papers.arxiv_2506_17804.exists_subtype_callSeq_of_hearsOwnGossip`, `Papers.arxiv_2506_17804.exists_smaller_counterexample_of_hearsOwnGossip` | Valid call schedule `calls : List (Sym2 V)` (`IsValidCallSeq calls`) and a don `v_star : V` who hears her own gossip (`HearsOwnGossip calls v_star`). | Removing `v_star` and redirecting her calls along the self-gossip cycle yields a valid schedule `L_sub` on `{u : V // u ≠ v_star}` of length $\le m - 2$ preserving all gossip transmission among $V \setminus \{v_{\star}\}$ and reducing any counterexample on $n + 1$ dons with $m \ge n + 1$ to $n$ dons with $m - 2$ calls. | `Papers.arxiv_2506_17804.HearsOwnGossip`, `Papers.arxiv_2506_17804.SimulatesWithout`, `SimpleGraph.gossipState`, `SimpleGraph.totalGossip`, `Papers.arxiv_2506_17804.optimalGossipCount` | Formalizes the Baker–Shostak cycle-rewiring construction (`SimulatesWithout.append_incident_same`, `SimulatesWithout.append_incident_ne`, `SimulatesWithout.exists_append_incident_move`) and verifies the exact threshold $2n + 1$ at $m \ge n + 1$. | `FAITHFUL` |
| Lemma 4 & Section 2.4 Bound (`main.tex:95-110`) | `Papers.arxiv_2506_17804.hearersCard_sub_incident_add_known_add_unrelated_le`, `Papers.arxiv_2506_17804.hearersCard_add_knownCard_add_unrelated_le`, `Papers.arxiv_2506_17804.hearersCard_add_knownCard_le`, `Papers.arxiv_2506_17804.two_mul_totalGossip_add_sum_unrelated_le`, `Papers.arxiv_2506_17804.two_mul_optimalGossipCount_eq_add_factor`, `Papers.arxiv_2506_17804.section24_printed_identity_counterexample`, `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six` | Valid call schedule `calls : List (Sym2 V)` (`IsValidCallSeq calls`) and don `v : V` who does not hear her own gossip (`¬ HearsOwnGossip calls v`); for the Section 2.4 bound, $n - 1 \le m \le 2n - 6$ and `∀ v, ¬ HearsOwnGossip calls v`. | For each don $v$, $a_v + b_v + c_v \le m + 2 + d_v$ (and $a_v + b_v \le m + 2 + d_v - c_v$); summing over all $v \in V$ gives $2N + \sum_v c_v \le n(m + 2) + 2m$ and establishes $N \le \text{optimalGossipCount } n\; m$ for $n - 1 \le m \le 2n - 6$, repairing the intermediate algebraic identity in `main.tex:108` (`## Formalization Notes` Item 1). | `SimpleGraph.hearersCard`, `SimpleGraph.knownCard`, `Papers.arxiv_2506_17804.passesGossipOf`, `Papers.arxiv_2506_17804.informsVertex`, `Papers.arxiv_2506_17804.incidentCallsCard`, `Papers.arxiv_2506_17804.unrelatedCallsCard` | Proves both unsubtracted and subtracted Lemma 4 forms guarding natural subtraction; refutes the printed `main.tex:108` display at $(n, m', m) = (6, 5, 5)$ and proves the amended identity `(m' - 4) * (n - 1 - m')`. | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Lemma 5 (`main.tex:113-125`) | `Papers.arxiv_2506_17804.SuffixConnectedFrom`, `Papers.arxiv_2506_17804.exists_disjointSwapEquiv_isolated_or_suffix_connected`, `Papers.arxiv_2506_17804.lemma5_literal_printed_counterexample`, `Papers.arxiv_2506_17804.exists_hearersCard_le_or_knownCard_le_sub_two` | Finite vertex set `V` of size `Fintype.card V = n` with $n \ge 4$ (resp. $n \ge 5$ for $m = 2n - 5$) and call schedule `calls : List (Sym2 V)` of length $\ge n - 2$ (resp. $= 2n - 5$). | Up to disjoint adjacent call swaps (`DisjointSwapEquiv calls c'`), either some don is absent from the first $n - 2$ calls of `c'`, or every call $e_{n-2+i}$ ($1 \le i \le n - 3$) shares a vertex with at least one of $e_{n-2}, e_{n-1}, \dots, e_{n-3+i}$ (repairing the omitted $e_{n-2}$ starting index in `main.tex:114`; `## Formalization Notes` Item 2); hence for $m = 2n - 5$, either $\exists v, a_v \le n - 2$ or $\exists v, b_v \le n - 2$. | `SimpleGraph.DisjointSwapEquiv`, `Papers.arxiv_2506_17804.treeComponents`, `Papers.arxiv_2506_17804.SuffixConnectedFrom`, `SimpleGraph.hearersCard`, `SimpleGraph.knownCard` | Provides a counterexample to the literal $e_{n-1}$ starting index on `Fin 5` under all standing hypotheses (`lemma5_literal_printed_counterexample`), and proves the intended $e_{n-2}$ statement via well-founded descent on $(|C_1| + |C_2|, |C_1|)$. | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Lemma 6 (`main.tex:127-136`) | `Papers.arxiv_2506_17804.not_mem_hearersOf_of_firstCall_lt`, `Papers.arxiv_2506_17804.hearersCard_lt_card_of_firstCall_lt`, `Papers.arxiv_2506_17804.isMutualFirstCall_of_hearersCard_eq_card`, `Papers.arxiv_2506_17804.isMutualFinalCall_of_knownCard_eq_card`, `Papers.arxiv_2506_17804.hearersCard_eq_of_isMutualFirstCall`, `Papers.arxiv_2506_17804.knownCard_eq_of_isMutualFinalCall` | Valid call schedule `calls` (`IsValidCallSeq calls`) with no self-gossip (`∀ v, ¬ HearsOwnGossip calls v`), first call `t₁` of `v₁` (`IsFirstCallOf calls v₁ t₁`, `calls[t₁] = s(v₁, v₂)`), and earlier call `t₀ < t₁` (`calls[t₀] = s(v₂, v₃)`). | Vertex `v₃` never hears `v₁`'s gossip (`v₃ ∉ hearersOf calls v₁`), so `hearersCard calls v₁ < Fintype.card V`; consequently $a_v = n$ implies $v$'s first call is mutual (`IsMutualFirstCall`), $b_v = n$ implies $v$'s final call is mutual (`IsMutualFinalCall`), mutual first callers have equal `hearersCard`, and mutual final callers have equal `knownCard`. | `Papers.arxiv_2506_17804.IsFirstCallOf`, `Papers.arxiv_2506_17804.IsFinalCallOf`, `Papers.arxiv_2506_17804.IsMutualFirstCall`, `Papers.arxiv_2506_17804.IsMutualFinalCall`, `SimpleGraph.hearersOf`, `SimpleGraph.hearersCard`, `SimpleGraph.knownCard` | Proved directly from `hearsOwnGossip_of_split` at split time $t_1 + 1$, together with its time-reversed final-call counterpart. | `GENERALIZES` |
| Lemma 7 & Section 2.5 Bound (`main.tex:137-153`) | `Papers.arxiv_2506_17804.one_le_unrelatedCallsCard_of_no_misc_isolated`, `Papers.arxiv_2506_17804.section25_sum_identity`, `Papers.arxiv_2506_17804.section25_printed_sum_counterexample`, `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_eq_two_mul_sub_five` | For Lemma 7: at most $n - 4$ miscellaneous calls (`(miscCalls calls).card + 4 ≤ Fintype.card V`) not isolating any vertex (`∀ w, ∃ t ∈ miscCalls calls, w ∈ calls[t]`); for Section 2.5 bound: `Fintype.card V = n`, $5 \le n$, `calls.length = 2 * n - 5`, `IsValidCallSeq calls`, and `∀ v, ¬ HearsOwnGossip calls v`. | Lemma 7 shows every don $v$ has at least one unrelated call (`1 ≤ unrelatedCallsCard calls v`, i.e. $c_v \ge 1$); combined with Lemma 4, Lemma 5, Lemma 6, and the repaired summed identity $2m + 2(n^2 - N) \ge 4n$ (`## Formalization Notes` Item 3), this rules out $N \ge n^2 - 2$ and proves `totalGossip calls ≤ optimalGossipCount n (2 * n - 5) = n ^ 2 - 3`. | `Papers.arxiv_2506_17804.mutualFirstCalls`, `Papers.arxiv_2506_17804.mutualFinalCalls`, `Papers.arxiv_2506_17804.miscCalls`, `Papers.arxiv_2506_17804.miscEdgeList`, `Papers.arxiv_2506_17804.unrelatedCallsCard` | Temporal-walk analysis on `miscEdgeList calls` shows any miscellaneous call passing on $v$'s gossip or informing $v$ lies in the component of $v$, $v$'s first caller, or $v$'s final caller, leaving a fourth component unrelated to $v$; witnesses the dropped factor of $2$ in `main.tex:147`. | `REPAIRED (with counterexample in ## Formalization Notes)` |
| Conjecture 8 (`main.tex:159-161`) | `SimpleGraph.ConferenceGreedyGossipConjectureAt`, `SimpleGraph.ConferenceGreedyGossipConjecture`, `SimpleGraph.exists_isGreedyConfCallSeq`, `SimpleGraph.conferenceGreedyGossipConjectureAt_zero`, `SimpleGraph.conferenceGreedyGossipConjectureAt_one`, `Papers.arxiv_2506_17804.conferenceGreedyGossip_two_of_le_two_mul_sub_five`, `Papers.arxiv_2506_17804.confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture`, `Papers.arxiv_2506_17804.exists_greedy_confCallSeq_of_conjecture` | Number of dons $n$, conference size $k$ ($2 \le k \le n$), and call count $m$ strictly less than the minimal number of $k$-person calls needed for complete gossiping (`¬ CanCompleteConfGossipIn n k m`). | Conjecture 8 is defined as the canonical universal `Prop` carrier `SimpleGraph.ConferenceGreedyGossipConjecture` (every greedy $k$-uniform conference-call sequence of length $m$ maximizes `confTotalGossip`); base cases $m = 0, 1$ and the greedy $2$-uniform star-schedule optimality case (`conferenceGreedyGossip_two_of_le_two_mul_sub_five`) are proved unconditionally under standard Lean axioms. | `SimpleGraph.confGossipStep`, `SimpleGraph.confGossipState`, `SimpleGraph.confTotalGossip`, `SimpleGraph.IsUniformCallSeq`, `SimpleGraph.IsGreedyConfCallSeq`, `SimpleGraph.CanCompleteConfGossipIn`, `SimpleGraph.ConferenceGreedyGossipConjecture` | Open conjecture formalized strictly as a universal `Prop` definition in `PaperLib/Combinatorics/SimpleGraph/TemporalGossip.lean`, never as an axiom. | `FAITHFUL` |

## Conditional Hypotheses

Theorem 1, Lemmas 2–7, the $m = 0, 1$ conference-call base cases, and the $k = 2$ greedy
star-schedule optimality theorem (`Papers.arxiv_2506_17804.conferenceGreedyGossip_two_of_le_two_mul_sub_five`)
are proved unconditionally under standard Lean axioms. The open conference-call generalization in
Section 3 (**Conjecture 8**, `main.tex:159-161`) is formalized as the canonical `Prop` predicate
`SimpleGraph.ConferenceGreedyGossipConjecture` in
`PaperLib/Combinatorics/SimpleGraph/TemporalGossip.lean` and passed explicitly as a hypothesis
`(hconj : ConferenceGreedyGossipConjecture)` to
`Papers.arxiv_2506_17804.confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture` and
`Papers.arxiv_2506_17804.exists_greedy_confCallSeq_of_conjecture`.

## Formalization Notes

All four items below are minor typographical discrepancies in intermediate displays, indices, or
parameter ranges of `main.tex` (`arXiv:2506.17804v1`). Each is locally repaired without affecting
Theorem 1 or any downstream deduction.

1. **Section 2.4 algebraic expansion (`main.tex:107-108`, `arXiv:2506.17804v1`)**
   - **Printed claim**: With $m = 2n - 2 - m'$ and $4 \le m' \le n - 1$, subtracting
     $n(m + 2) + 2m$ from $2n^2 - 2(1 + 2 + \dots + (m' - 1))$ is printed as
     $-m'^2 + (n + 3)m' - 4(n + 1) = (m' - 4)(n + 1 - m')$.
   - **Note**: Substituting $m = 2n - 2 - m'$ gives
     $2n^2 - m'(m' - 1) - (n(2n - m') + 4n - 4 - 2m') = -m'^2 + (n + 3)m' - 4(n - 1) = (m' - 4)(n - 1 - m')$.
     At $(n, m', m) = (6, 5, 5)$ (within $4 \le m' \le n - 1$), the actual difference equals $0$,
     whereas the printed left-hand side evaluates to $-8$ and the printed right-hand side evaluates
     to $2$ (witnessed under standard Lean axioms in
     `Papers.arxiv_2506_17804.section24_printed_identity_counterexample`).
   - **Formalization**: `Papers.arxiv_2506_17804.two_mul_optimalGossipCount_eq_add_factor` proves the
     exact identity $2 \cdot \mathrm{optimalGossipCount}(n, m) = (n(m + 2) + 2m) + (m' - 4)(n - 1 - m')$,
     which remains non-negative on the stated range $4 \le m' \le n - 1$ and yields
     `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six`.

2. **Lemma 5 starting-call index (`main.tex:114`, `arXiv:2506.17804v1`)**
   - **Printed claim**: Lemma 5 states that after the first $n - 2$ calls, either some don has not
     been in a call, or the calls can be permuted so that for $1 \le i \le n - 3$, $e_{n-2+i}$ is
     not disjoint from all of $e_{n-1}, e_n, \dots, e_{n-3+i}$.
   - **Note**: At $i = 1$, the index range $e_{n-1}, \dots, e_{n-2}$ is empty, so the literal
     printed disjunction fails whenever every don appears in the first $n - 2$ calls across all
     disjoint-swap equivalent permutations. On $n = 5$ dons, the valid no-self-gossip schedule
     `[s(0, 1), s(1, 2), s(3, 4), s(2, 4), s(1, 3)]` of length $2n - 5 = 5$ refutes the literal
     printed statement under standard Lean axioms in
     `Papers.arxiv_2506_17804.lemma5_literal_printed_counterexample`.
   - **Formalization**: As used in the paper's own proof (`main.tex:118`, "disjoint from every call since
     $e_{n-2}$") and subsequent deduction (`main.tex:123`, "the last $n - 2$ calls are connected as
     a graph"), the preceding call range starts at $e_{n-2}$, namely
     $e_{n-2}, e_{n-1}, \dots, e_{n-3+i}$. This intended statement is formalized in
     `Papers.arxiv_2506_17804.exists_disjointSwapEquiv_isolated_or_suffix_connected` and yields
     `Papers.arxiv_2506_17804.exists_hearersCard_le_or_knownCard_le_sub_two`.

3. **Section 2.5 summed inequality (`main.tex:147`, `arXiv:2506.17804v1`)**
   - **Printed claim**: Summing $d_i + (n - a_i) + (n - b_i) \ge 3 + c_i$ over $i = 1, \dots, n$
     when $c_i \ge 1$ for all $i$ is printed as yielding $2m + (n^2 - N) \ge 4n$, whence
     $N \le n^2 - 5$.
   - **Note**: Because $\sum_{i=1}^n (n - a_i) = n^2 - N$ and
     $\sum_{i=1}^n (n - b_i) = n^2 - N$, the actual sum is $2m + 2(n^2 - N) \ge 4n$ (omitting the
     factor of $2$ on $n^2 - N$ undercounts the sum whenever $N < n^2$, as witnessed under standard
     Lean axioms in `Papers.arxiv_2506_17804.section25_printed_sum_counterexample`).
   - **Formalization**: `Papers.arxiv_2506_17804.section25_sum_identity` establishes the exact identity
     $\sum_v (d_v + (n - a_v) + (n - b_v)) = 2m + 2(n^2 - N)$, from which $m = 2n - 5$ and
     $c_i \ge 1$ indeed yield $N \le n^2 - 5$ and
     `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_eq_two_mul_sub_five`.

4. **Section 2.1 second-phase call range (`main.tex:57`, `arXiv:2506.17804v1`)**
   - **Printed claim**: Section 2.1 defines the second phase as $\epsilon_{n-1+t} = \{v_1, v_{t+1}\}$
     for $1 \le t \le n - 1$ ("the last $n - 1$ calls"), which gives $2n - 2$ calls in total.
   - **Note**: In Theorem 1 (`main.tex:44-45`), the sequence has $2n - 3$ calls in total ("dons
     $2,3,\dots,n$ call don $1$, then don $1$ calls dons $2,3,4,\dots,n-1$"), matching both the
     Abstract (`main.tex:32`, "$N$ reaches $n^2$ only when $m = 2n - 3$") and the Section 2.1
     knowledge formula (`main.tex:60`, $m = 2n - 2 - m'$ with $1 \le m' \le n - 1$, giving
     $m \le 2n - 3$). After the first $2n - 3$ calls, every don already knows all $n$ gossips, so the
     extra $t = n - 1$ call $\{v_1, v_n\}$ produces zero gossip gain.
   - **Formalization**: `Papers.arxiv_2506_17804.secondPhaseCalls` uses the $n - 2$ calls
     ($1 \le t \le n - 2$) of Theorem 1 (`main.tex:44-45`), giving `starCallPool` of length $2n - 3$,
     and `Papers.arxiv_2506_17804.secondPhaseCalls_printed_last_redundant` proves under standard Lean
     axioms that for every $n \ge 2$, `totalGossip (starCallPool n) = n ^ 2` and appending the
     extra call `{0, n - 1}` produces zero gossip gain (`stepGossipGain = 0`).

## Source & Attribution

- **Title**: *Greedy Gossiping*
- **Author(s)**: Kada K. Williams (Kada Williams)
- **Copyright**: Copyright © 2025 Kada Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17804 (`arXiv:2506.17804v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
