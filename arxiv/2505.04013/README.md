# SAT-Solving the Poset Cover Problem (`arXiv:2505.04013`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *SAT-Solving the Poset Cover Problem*
- **Author(s)**: Chih-Cheng Rex Yuan, Bow-Yaw Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.04013 (`arXiv:2505.04013`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, worked examples, propositional SAT encodings, and theoretical results (Sections 2–4 and Appendix A) of *SAT-Solving the Poset Cover Problem* (`arXiv:2505.04013`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero megatheorem axioms. The empirical Z3 timing experiments and plots in Section 5 (`main.tex:431-466`) are experimental benchmarks and are outside the formal theorem scope.

The formalization builds directly on upstream `Mathlib` (`Mathlib.Order.Defs.Unbundled`, `Mathlib.Order.Cover`, `Mathlib.Order.Extension.Linear`, `Mathlib.Combinatorics.SimpleGraph.*`), `Cslib` (`Cslib.Logics.Propositional.Defs`), and `CslibFrontier` (`CslibFrontier.Logics.Propositional.Semantics`, `CslibFrontier.Logics.Propositional.CNF`, `CslibFrontier.Logics.Propositional.TseitinCNF`).

## Modules

- [`Papers/arxiv_2505_04013/Posets.lean`](Papers/arxiv_2505_04013/Posets.lean): extensional `Poset` and `LinearPoset` structures (interoperating with Mathlib's `IsPartialOrder`, `IsLinearOrder`, `CovBy`, and `extend_partialOrder`), linear extensions `LinearExt`, languages `lang`, intersection posets `interPoset`, Szpilrajn's extension and intersection theorems (`lang_nonempty`, `le_iff_forall_mem_lang`), and the Poset Cover Problem (`IsPosetCover`, `IsMinPosetCover`, `minCoverCard`).
- [`Papers/arxiv_2505_04013/SwapGraph.lean`](Papers/arxiv_2505_04013/SwapGraph.lean): adjacent transpositions (`SwapAt`, `SwapAdj`), swapping function (`swapFn`), swap graphs (`fullSwapGraph`, `swapGraph`), component moats (`moatComp`, `moat`), directed/unordered inversion sets (`dirInversions`, `unordInversions`, `invCount`), swapping sequences (`IsSwapSeq`, `IsMinSwapSeq`), and Appendix A Lemmas 1–6 (including the literal counterexample and sharp repairs for Appendix Lemma 3).
- [`Papers/arxiv_2505_04013/Connectivity.lean`](Papers/arxiv_2505_04013/Connectivity.lean): Appendix Theorem 2 (`theorem:connected`), Appendix Corollaries 1–2 (`corollary:final`), the Section 4 single-poset special case, moat isolation, and the Section 3.3.4 divide-and-conquer additivity across connected components of the swap graph.
- [`Papers/arxiv_2505_04013/SatReduction.lean`](Papers/arxiv_2505_04013/SatReduction.lean): Section 3 propositional SAT encodings on `Cslib.Logic.PL.Proposition` (bridged to 3-CNF via `Cslib.Logic.PL.Proposition.tseitinCNF`), Section 3.2.1 Theorem 1, Section 3.2.2 Proposition 1 (equisatisfiability, active/minimal model equivalence, and clarifying counterexamples), Section 3.3.2 XOR encoding, and Section 3.3.3 skipping-`L` encodings.
- [`Papers/arxiv_2505_04013/Examples.lean`](Papers/arxiv_2505_04013/Examples.lean): Examples 1–3 (`example:posetp`, `example:posetl`, `example:cover example`, Figures 1–4) and concrete intended-domain non-vacuity witnesses for the SAT threshold of Example 3.
- [`Papers/arxiv_2505_04013.lean`](Papers/arxiv_2505_04013/): top-level re-export umbrella.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2505_04013` |
| :--- | :--- |
| Example 1 (`example:posetp`, L100–105, L164, L341, L486, Figs. 1 & 4) | `ex1PosetP`, `ex1PosetP_covered_iff`, `ex1PosetP_incomp_bc`, `ex1PosetP_lang`, `ex1_swapAt` |
| Example 2 (`example:posetl`, L133–136, L162–164, Fig. 2) | `linABCD`, `ex2_linearExt`, `ex2_lang` |
| Definition 1 (`definition:pcp`, L169–174) | `IsPosetCover`, `IsMinPosetCover`, `minCoverCard` |
| Example 3 (`example:cover example`, L177–180, L279, Fig. 3) | `ex3Upsilon`, `ex3PosetA`, `ex3PosetB`, `ex3PosetD`, `ex3_two_distinct_minPosetCovers`, `ex3_sat_threshold` |
| Section 3.1 Basic Constraints (L288–310) | `SatAtom`, `antisymmFormula`, `transFormula`, `posetAxiomsFormula`, `linearFormula`, `linExtFormula` |
| Section 3.2.1 Theorem 1 (L332–334) | `naiveFormula_satisfiable_iff_indexed_cover`, `naiveFormula_satisfiable_iff_exists_cover_le`, `naiveFormula_satisfiable_iff_minCoverCard_le`, `naiveFormula_tseitinCNF_satisfiable_iff` |
| Section 3.2.2 Swap Graph & Moat (L341–388) | `SwapAt`, `SwapAdj`, `swapGraph`, `moatComp`, `moat`, `mem_moat_iff`, `moat_subset_compl`, `swapGraphFormula` |
| Section 3.2.2 Proposition 1 (L392–397) | `swapGraphFormula_satisfiable_iff_naiveFormula_satisfiable`, `swapGraphFormula_eval_iff_naiveFormula_eval_of_active`, `swapGraphFormula_eval_iff_naiveFormula_eval_of_min`, `swapGraphFormula_tseitinCNF_satisfiable_iff`, `counterexample_proposition1_model_level`, `counterexample_proposition1_empty` |
| Section 3.3.2 XOR Encoding (L403–411) | `xorLinearFormula`, `xorEncoding_eval` |
| Section 3.3.3 Skipping `L` (L413–421) | `linExtFormula_contrapositive_eval`, `linExtFormula_skipL_eval`, `skipLNaiveFormula_satisfiable_iff`, `skipLSwapGraphFormula_satisfiable_iff` |
| Section 3.3.4 Divide and Conquer (L423–424) | `existsUnique_compSet_of_lang_subset`, `minCoverCard_eq_sum_components` |
| Section 4 Special Case & Szpilrajn intersection (L426–430) | `le_iff_forall_mem_lang`, `interPoset_lang`, `isMinPosetCover_singleton_interPoset` |
| Appendix Lemma 1 (L488–490) | `exists_incomp_covered_of_nonempty` |
| Appendix Lemma 2 (L492–494) | `exists_linearExt_covered_swap` |
| Appendix Lemma 3 (L496–498) | `counterexample_appendix_lemma3_literal`, `appendix_lemma3_repaired_dir`, `appendix_lemma3_repaired_incomp`, `card_complInterLe` |
| Appendix Lemma 4 (L500–502) | `dirInversions_eq_diff_inter`, `unordInversions_eq_incomp_inter` |
| Appendix Lemma 5 (L504–506) | `swapGraph_lang_dist_eq_invCount` |
| Appendix Lemma 6 (L508–510) | `linearExt_of_mem_minSwapSeq` |
| Appendix Theorem 2 (`theorem:connected`, L512–515) | `swapGraph_lang_connected`, `swapGraph_lang_connected_by_minSwapSeq` |
| Appendix Corollary 1 (L517–519) | `exists_poset_lang_eq_iff_minSwapSeq_closed` |
| Appendix Corollary 2 (`corollary:final`, L521–524) | `lang_interPoset_eq_iff` |

## Formalization Notes

1. **Appendix Lemma 3 (`main.tex:496-498`, `arXiv:2505.04013`)**: The printed statement writes $\leq_L \cap \leq_{L'} \subseteq \parallel_P$ and $\lvert\overline{\leq_L \cap \leq_{L'}}\rvert = \mathrm{inv}(L, L')$. Both clauses require a small notational clarification:
   - Pairs in $\leq_L \cap \leq_{L'}$ are comparable in both $L$ and $L'$ (including all reflexive pairs and all strict relations of $P$), so they need not belong to $\parallel_P$.
   - Under the full ordered-pair complement $\overline{R} = (\Omega \times \Omega) \setminus R$ (as used in Section 3.3.3, `main.tex:420`), `Papers.arxiv_2505_04013.card_complInterLe` establishes $\lvert (\Omega \times \Omega) \setminus (\leq_L \cap \leq_{L'}) \rvert = \binom{\lvert\Omega\rvert}{2} + \mathrm{inv}(L, L')$, which strictly exceeds $\mathrm{inv}(L, L')$ whenever $\lvert\Omega\rvert \ge 2$.
   - Both literal clauses are refuted on Example 1 ($\Omega = \mathrm{Fin}\,4$, $L = \texttt{abcd}$, $L' = \texttt{acbd}$) by `Papers.arxiv_2505_04013.counterexample_appendix_lemma3_literal`.
   - The intended statements hold cleanly when replacing $\leq_L \cap \leq_{L'}$ with either the relative complement $\leq_L \setminus (\leq_L \cap \leq_{L'})$ (`Papers.arxiv_2505_04013.appendix_lemma3_repaired_dir`) or the unordered incomparability set of the intersection poset $L \cap L'$ (`Papers.arxiv_2505_04013.appendix_lemma3_repaired_incomp`), and all downstream Appendix results follow without modification.

2. **Section 3.2.2 Proposition 1 (`main.tex:392-397`, `arXiv:2505.04013`)**: For every nonempty input set $\Upsilon$ and every cover size $k \in \mathbb{N}$, the swap-graph and naive SAT encodings are equisatisfiable (`Papers.arxiv_2505_04013.swapGraphFormula_satisfiable_iff_naiveFormula_satisfiable`), and at the minimum cover size $k = \mathrm{minCoverCard}(\Upsilon)$ (where the incremental search of Section 3.2 terminates) they are model-by-model equivalent (`Papers.arxiv_2505_04013.swapGraphFormula_eval_iff_naiveFormula_eval_of_min`).
   - At non-minimal $k > \mathrm{minCoverCard}(\Upsilon)$, a satisfying assignment of the swap-graph formula may assign an unused slot $P_i$ to a poset whose language lies entirely outside $\Upsilon \cup \mathrm{moat}(\Upsilon)$, which satisfies all moat constraints yet violates the naive constraints; this is witnessed on $\Omega = \mathrm{Fin}\,3$, $\Upsilon = \{\texttt{012}\}$, $k = 2$ by `Papers.arxiv_2505_04013.counterexample_proposition1_model_level`. (Replacing any inactive slot by an active slot restores a model of the naive encoding, yielding equisatisfiability.)
   - For the degenerate empty input $\Upsilon = \emptyset$ with $k = 1$, even equisatisfiability separates (`Papers.arxiv_2505_04013.counterexample_proposition1_empty`), so the standard standing assumption $\Upsilon \neq \emptyset$ is stated explicitly.
