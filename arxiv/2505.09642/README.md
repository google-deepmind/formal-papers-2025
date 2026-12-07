# Experimental algorithms for the dualization problem (`arXiv:2505.09642`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Experimental algorithms for the dualization problem** by Mauro Mezzini, Fernando Cuartero Gomez, Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, and Fernando L. Pelayo (`arXiv:2505.09642`).

## Source & Attribution

- **Title**: *Experimental algorithms for the dualization problem*
- **Author(s)**: Mauro Mezzini, Fernando Cuartero Gomez, Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, Fernando L. Pelayo
- **Copyright**: Copyright © 2025 Mauro Mezzini, Fernando Cuartero Gomez, Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, Fernando L. Pelayo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09642 (`arXiv:2505.09642v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

- **Sound definitions, preliminaries, and Section 3 algorithms**: Every mathematical definition, preliminary proposition/lemma (Proposition 1, Lemmas 2–5, Algorithm 1, bipartite Levi graph connectivity and component bijection), and every original Section 3 algorithm, correctness theorem, and running example (Lemma 9, Algorithm 2 / Lemma 11, connected-component hitting-set factorization, Algorithm 3 / Lemma 13, Examples 8, 12, and 14, Algorithm 4 soundness, completeness, minimum-weight optimality, and inclusion-minimal hitting-set extraction, plus the Section 4 generator invariant) is proved in full on canonical upstream carriers (`Cslib.BitString`, `Cslib.BooleanFunction`, `Cslib.majority`, `Cslib.BitString.IsBalanced`, `Mathlib`'s `Hypergraph`, `TauCeti`'s central binomial bound, and `PaperLib`'s `Hypergraph.leviGraph`, `Hypergraph.components`, `Finset.IsTransversal`, `Finset.transversalDual`, `Finset.AreMutuallyIntersecting`, and `Finset.fkDualize`).
- **Refuted Section 2 complexity claims and Remark 10**: Two recalled Section 2 complexity theorems (`main.tex:143-154`, together with the deductions at `main.tex:142,146`) and Remark 10 (`main.tex:202-204`) are refuted by compiling counterexample theorems under standard Lean axioms, paired with sharp repaired theorems (see `## Formalization Notes` below). Section 4 empirical runtime timings (`Table 1`, `main.tex:325-347`) and Section 5 future-work remarks are experimental benchmarks with no formal theorem statement.

## Modules

- `Papers/arxiv_2505_09642.lean`: top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2505_09642/Defs.lean`: positive Boolean functions, positive and irredundant DNFs (PIDNFs), prime implicants and PIDNF uniqueness, mutual and self-duality bridged to `Finset.transversalDual`, active hypergraphs (`toActiveHypergraph`), bipartite Levi graph connectivity and component bijection, vertex deletion `H - p`, neighborhoods `N_H(s)`, and hitting sets `hit_H`, `hit_H(e, s)`.
- `Papers/arxiv_2505_09642/Preliminaries.lean`: Proposition 1 (`prop:intersection`), Lemmas 2–5 (`less_than_2`, `balanced`, `self-dual`, `number_of_implicants`), Algorithm 1 (`alg:algoritm_dual`), and 1:1 recall of Fredman–Khachiyan Algorithm B (`Finset.fkDualize`).
- `Papers/arxiv_2505_09642/ComplexityAnalysis.lean`: refutations and sharp repairs for Theorem `polynomial-dual` (`main.tex:143-145`) and the unlabeled Section 2 complexity theorem (`main.tex:146-154`).
- `Papers/arxiv_2505_09642/HittingSetCounting.lean`: zero-set/hitting-set bijection, Lemma 9 (`hit_subset`), counterexamples and sharp repairs for Remark 10 (`deletion`), Algorithm 2 and Lemma 11 (`algorithm_subset`), connected-component factorization, Algorithm 3 and Lemma 13 (`algCountHittingSets`), and Examples 8, 12, and 14.
- `Papers/arxiv_2505_09642/MinimalHittingSetSearch.lean`: Algorithm 4 (`alg:minimal_hitting_sets`) soundness, completeness, minimum-weight optimality, inclusion-minimal hitting-set extraction, Section 4 generator invariant, and unconditional non-degenerate joint-hypothesis witnesses.

## Source-to-Lean Inventory

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2505_09642` |
| :--- | :--- |
| Section 1 definitions (`main.tex:56-76`) | `complVec`, `termEval`, `evalPosDNF`, `IsPrimeImplicant`, `IsIrredundantPosDNF`, `IsPIDNF`, `primeImplicants`, `isPIDNF_iff_eq_primeImplicants`, `dualFn`, `AreMutuallyDual`, `IsSelfDual`, `areMutuallyDual_evalPosDNF_iff_transversalDual` |
| Decimal complement (`main.tex:83`) | `val_equivFin_add_complVec`, `val_equivFin_complVec` |
| Proposition 1 (`prop:intersection`, `main.tex:86-91`) | `prop_intersection`, `prop_intersection_of_evalPosDNF` |
| Lemma 2 (`less_than_2`, `main.tex:95-97`) | `lemma_less_than_2`, `lemma_less_than_2_fin` |
| Lemma 3 (`balanced`, `main.tex:99-101`) | `lemma_balanced`, `lemma_balanced_general` |
| Lemma 4 (`self-dual`, `main.tex:103-105`) | `lemma_self_dual`, `lemma_self_dual_general` |
| Lemma 5 (`number_of_implicants`, `main.tex:108-111`) | `majorityDNF`, `evalPosDNF_majorityDNF`, `lemma_number_of_implicants` |
| Algorithm 1 (`alg:algoritm_dual`, `main.tex:126-138`) | `algorithmDualSum`, `algorithmDual`, `algorithmDualSum_eq_full_sum`, `algorithmDual_eq_true_iff_isSelfDual` |
| Fredman–Khachiyan Algorithm B (`main.tex:77`) | `fredman_khachiyan_dualize_correct`, `fredman_khachiyan_dualize_calls_le` |
| Theorem 6 (`polynomial-dual`, `main.tex:143-145`) | Refuted by `not_isBigO_algorithmDualIterations_starClique`, `not_isBigO_algorithmDualCost_starClique`, `not_isBigO_algorithmDualCost_of_isIrredundantPosDNF`, `not_isBigO_algorithmDualCost_majorityDNF`; repaired by `algorithmDualCost_isBigO_of_two_pow_le_poly`, `algorithmDualCost_majorityDNF_isBigO` |
| Unlabeled Theorem (`main.tex:146-154`) | Deductions refuted by `not_isBigO_quasipoly_log_div_loglog_of_poly`, `not_isBigO_quasipoly_log_of_poly`, `not_isBigO_fkBound_of_poly`, `not_isBigO_algorithmDualIterations_starClique`, `fkDualize_singleton_calls_le`; repaired lower-bound regime in `algorithmDualCost_isBigO_of_two_pow_le_poly` |
| Section 2.1 hypergraphs & Levi graph (`main.tex:159-175`) | `vertexSet`, `toActiveHypergraph`, `componentsEquivLeviConnectedComponent`, `isConnected_toActiveHypergraph_iff_leviGraph_connected`, `removeVertices`, `edgeNeighborhood`, `hittingSets`, `card_hittingSets_empty` |
| Zero-set / hitting-set equivalence (`main.tex:184-185`) | `card_evalPosDNF_eq_false_eq_card_hittingSets`, `not_isSelfDual_iff_card_hittingSets_gt` |
| Lemma 9 (`hit_subset`, `main.tex:190-196`) | `lemma_hit_subset_disjoint`, `lemma_hit_subset_biUnion`, `lemma_hit_subset_card_sum`, `lemma_hit_subset_nonempty_of_isAntichain` |
| Remark 10 (`deletion`, `main.tex:202-204`) | Refuted for `|p| ≥ 2` by `counterexample_remark_deletion`, `counterexample_remark_deletion_selfDual`; repaired by `card_removeVertices_eq_of_card_le_one`, `empty_notMem_removeVertices_of_ssubset` |
| Algorithm 2 & Lemma 11 (`algorithm_subset`, `main.tex:211-234`) | `algHittingSetsSubset`, `card_h2_lt_card`, `lemma_algorithm_subset` |
| Component product formula (`main.tex:241`) | `hypergraphComponents`, `card_hittingSets_union_of_disjoint_vertexSet`, `card_hittingSets_eq_prod_components` |
| Algorithm 3 & Lemma 13 (`alg:hitting_sets`, `main.tex:253-285`) | `algCountHittingSets`, `lemma_algCountHittingSets_correct`, `counterexample_alg3_line263_literal_subscript` |
| Running Examples 8, 12, 14 (`main.tex:166-168,236-238,288-292`) | `exampleHypergraph`, `example_one_deletion`, `example_two_subset_zero`, `example_three_self_dual` |
| Algorithm 4 (`alg:minimal_hitting_sets`, `main.tex:297-314`) | `algSearchMinimalHittingSet`, `algSearchMinimalHittingSet_sound`, `algSearchMinimalHittingSet_eq_none_iff_isSelfDual`, `algSearchMinimalHittingSet_min_weight`, `algSearchMinimalHittingSet_isMinimalTransversal`, `algSearchMinimalHittingSet_empty_edge_case` |
| Section 4 generator invariant (`main.tex:318`) | `generatorStep_preserves_pidnf_and_intersect` |

## Formalization Notes

1. **Theorem `polynomial-dual` (`main.tex:142-145`, `arXiv:2505.09642`)**:
   - The text estimates the cost of Algorithm Dual as `O(2^n · n · N)` and concludes an asymptotic complexity of `O(N^2 log N)` whenever `N = O(2^n)`, citing Lemma 5's majority family `Φ` as an example.
   - Two distinct obstructions arise:
     - First, `N = O(2^n)` is an *upper* bound satisfied by every PIDNF (`Papers.arxiv_2505_09642.card_le_two_pow_of_isIrredundantPosDNF`). On the self-dual PIDNF family `starCliqueDNF n = {{0, i} | 1 ≤ i < n} ∪ {{1, …, n - 1}}` (`n ≥ 3`), every variable is active (`vertexSet_starCliqueDNF`), `|F_n| = n`, and Algorithm Dual's `2^{n-1}` loop iterations alone fail to be `O(N^d)` for every degree `d` (`Papers.arxiv_2505_09642.not_isBigO_algorithmDualIterations_starClique`, `Papers.arxiv_2505_09642.not_isBigO_algorithmDualCost_starClique`).
     - Second, by Sperner's theorem combined with `Nat.choose_middle_mul_sqrt_le_two_pow`, every PIDNF on `n` variables satisfies `|F| · √(n + 1) ≤ 2^n` (`card_mul_sqrt_le_two_pow_of_isIrredundantPosDNF`). Consequently, for *every* sequence of PIDNFs with `|F_n| ≥ 2` eventually — including the maximum-size majority family `majorityDNF (2k + 1)` of Lemma 5 — the cost `2^n · n · N` is not `O(N^2 log N)` (`Papers.arxiv_2505_09642.not_isBigO_algorithmDualCost_of_isIrredundantPosDNF`, `Papers.arxiv_2505_09642.not_isBigO_algorithmDualCost_majorityDNF`).
   - **Sharp repair**: Under the reversed *lower-bound* hypothesis `2^n ≤ C · N^d` (`d ≥ 1`), Algorithm Dual runs in `O(N^{d+1} log N)` (`Papers.arxiv_2505_09642.algorithmDualCost_isBigO_of_two_pow_le_poly`); on Lemma 5's majority family, it runs in `O(N^2 (log N)^2)` (`algorithmDualCost_majorityDNF_isBigO`), which is polynomial in `N`.
   - Downstream results not formalized (depend on Theorem 6): the unqualified polynomial-in-`N` bullet of Theorem 7 (`main.tex:148-154`) under `N = O(2^n)`.

2. **Unlabeled Complexity Theorem (Theorem 7) and complexity deductions (`main.tex:146-154`, `arXiv:2505.09642`)**:
   - Line 146 asserts that if `N = O(n^k)` then Fredman–Khachiyan's `N^{o(log N)}` bound simplifies to `O(n^{k^2})`. In fact, substituting `N = n^k` (`k ≥ 1`) yields quasi-polynomial growth in `n`: neither `N^{log N}`, nor `N^{log N / log log N}`, nor `Finset.fkBound (n^k)` is `O(n^C)` for any fixed `C` (`Papers.arxiv_2505_09642.not_isBigO_quasipoly_log_of_poly`, `Papers.arxiv_2505_09642.not_isBigO_quasipoly_log_div_loglog_of_poly`, `Papers.arxiv_2505_09642.not_isBigO_fkBound_of_poly`). Whether hypergraph dualization admits a polynomial-time algorithm when `N = O(n^k)` remains an open problem.
   - Line 146 also asserts that when `N = O(2^n)`, every algorithm has complexity `Ω(2^n)`, and Bullet 2 (`main.tex:152`) claims polynomial complexity in `N` when `N = O(2^n)`. Because `N ≤ 2^n` holds for every PIDNF, the singleton PIDNF `{{0}}` satisfies `N = 1 ≤ 2^n` while `Finset.fkDualize` uses at most `2` calls (`Papers.arxiv_2505_09642.fkDualize_singleton_calls_le`), and `starCliqueDNF n` satisfies `N = n ≤ 2^n` while Algorithm Dual takes `2^{n-1}` iterations (`Papers.arxiv_2505_09642.not_isBigO_algorithmDualIterations_starClique`). The valid dense-input polynomial regime `2^n ≤ C · N^d` is formalized in `Papers.arxiv_2505_09642.algorithmDualCost_isBigO_of_two_pow_le_poly`.
   - Downstream results not formalized (depend on Theorem 7): both unconditional polynomial-time claims of Theorem 7 (`main.tex:148-154`). (All Section 3 algorithms and correctness proofs are logically independent of these Section 2 complexity claims and are formalized in full.)

3. **Remark 10 (`deletion`, `main.tex:202-204`, `arXiv:2505.09642`)**:
   - Remark 10 states that for a PIDNF `H` satisfying `eq:intersect`, `e ∈ H`, and `p ⊂ e`, vertex deletion preserves the number of hyperedges: `|H - p| = |H|`.
   - When `|p| ≥ 2`, distinct hyperedges can coincide after deleting `p`. This is witnessed both by the 3-edge PIDNF `H = {{0, 1, 2}, {0, 3}, {1, 3}}` on `Fin 4` with `e = {0, 1, 2}`, `p = {0, 1}` (`|H - p| = 2 ≠ 3 = |H|`, `counterexample_remark_deletion`) and by Lemma 5's own self-dual majority PIDNF `majorityDNF 5` on `Fin 5` with `e = {0, 1, 2}`, `p = {0, 1}` (`|H - p| = 7 < 10 = |H|`, `counterexample_remark_deletion_selfDual`).
   - **Sharp repairs & downstream independence**: `|H - p| = |H|` holds whenever `|p| ≤ 1` in any PIDNF (`card_removeVertices_eq_of_card_le_one`), and `∅ ∉ H - p` with `e \ p ∈ H - p` holds for every `p ⊂ e` (`empty_notMem_removeVertices_of_ssubset`). Furthermore, Lemma 11 (`lemma_algorithm_subset`) holds unconditionally for every finite hypergraph without invoking Remark 10.

4. **Algorithm 3 line 4 subscript (`main.tex:263`, `arXiv:2505.09642`)**:
   - Line 263 of Algorithm 3 writes `nhit_i ← ∑_{s ⊆ e, s ≠ ∅} |hit_H(e, s)|` instead of `|hit_{G_i}(e, s)|` (contrary to the prose on `main.tex:241`, the commented loop on `main.tex:267`, and Example 14 on `main.tex:289`). On Example 14's own two-component subhypergraph `H₂ = {{4}, {1, 2}}`, summing over `hit_{H₂}(e, s)` in both components multiplies `3 · 3 = 9 ≠ 3 = |hit_{H₂}|` (`counterexample_alg3_line263_literal_subscript`). Formalizing the intended component-wise sum `hit_{G_i}(e, s)` yields full correctness in `lemma_algCountHittingSets_correct`.

5. **Algorithm 4 empty-hypergraph boundary (`main.tex:305`, `arXiv:2505.09642`)**:
   - Because Algorithm 4 loops over Hamming weights `1 ≤ i ≤ ⌊n/2⌋`, on `F = ∅` (where `evalPosDNF ∅ ≡ false` is not self-dual) it skips `w(0) = 0` and returns `True` (`algSearchMinimalHittingSet_empty_edge_case`). Whenever `F` is nonempty (automatic when `1 ≤ n` and `V(F) = univ`), Algorithm 4 is both sound and complete (`algSearchMinimalHittingSet_eq_none_iff_isSelfDual`, `algSearchMinimalHittingSet_eq_none_iff_isSelfDual_of_vertexSet`) and returns an inclusion-minimal hitting set in `F.transversalDual \ F` (`algSearchMinimalHittingSet_isMinimalTransversal`).
