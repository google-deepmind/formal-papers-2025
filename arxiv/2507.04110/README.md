# Low Sets and Closure Properties of Counting Function Classes (`arXiv:2507.04110`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Low Sets and Closure Properties of Counting Function Classes*
- **Author(s)**: Yaroslav Ivanashev
- **Copyright**: Copyright © 2025 Yaroslav Ivanashev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04110 (`arXiv:2507.04110v2`, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, and corollaries of Yaroslav Ivanashev, *"Low Sets and Closure Properties of Counting Function Classes"* (`arXiv:2507.04110v2`) in Lean 4 on top of `Mathlib` and `CslibFrontier`, verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All complexity classes (`P`, `NP`, `coNP`, `UP`, `coUP`, `SPP`, `PP`, `C_=P`, `PH`, `Σ^P_k`, `#P`, `GapP`) reuse canonical `CslibFrontier` carriers directly, while `TotP` is defined natively via nonblocking halting branch counts on `MultiTapeCTM` (and proved equivalent to pruned binary trees) and `SpanP`, `NPSV_t`, `UPSV_t`, `Low(C)`, `Low_f(C)`, and word-valued function oracles are formalized cleanly on top of `CslibFrontier`'s polynomial-time and oracle-machine models.

## Modules

- `Papers/arxiv_2507_04110.lean`: umbrella export of all submodules.
- `Papers/arxiv_2507_04110/FuncOracle.lean`: word-valued function oracles, general open-oracle substitution, and 1-query metric-reduction equivalence.
- `Papers/arxiv_2507_04110/OracleClasses.lean`: prefix-graph (`pregraph`) equivalence, `FP`, `FP_+`, `GapP_+`, and relativized/query-bounded classes.
- `Papers/arxiv_2507_04110/TotPTree.lean`: native `MultiTapeCTM` `TotP` definition and bidirectional equivalence with pruned binary trees (`TotP_eq_TotPTree`).
- `Papers/arxiv_2507_04110/TotPBasic.lean`: pruned-tree combinatorics, `GapP` difference characterizations, and `TotP` closure properties.
- `Papers/arxiv_2507_04110/TotP.lean`: deterministic DFS for polynomially bounded `TotP`, `#P = TotP ↔ P = NP` (Theorem 2.4(1)), `Low(TotP) = P` (Theorem 3.2(5)), and `Low_f(TotP) = FP` (Theorem 3.3(4)).
- `Papers/arxiv_2507_04110/SpanP.lean`: `SpanP` and relativizations, Lemma 2.5, Theorem 2.4(2)–(3), and Theorem 3.2(3)–(4).
- `Papers/arxiv_2507_04110/TodaWatanabe.lean`: Toda–Watanabe reduction `SpanP ⊆ FP_+^{#P[1]}` and Proposition 2.6.
- `Papers/arxiv_2507_04110/SingleValued.lean`: `NPSV_t`, `UPSV_t` (Definition 2.7), Proposition 2.8, Definition 3.1, Theorems 3.2–3.3, and Propositions 4.1–4.4.
- `Papers/arxiv_2507_04110/Composition.lean`: trailing-ones multi-function packing, Lemma 6.1, Corollary 6.2, Proposition 2.3, and Theorems 5.1–5.5.
- `Papers/arxiv_2507_04110/SingleQueryReductions.lean`: Proposition 6.3 (`#P^{#P} = #P^{#P[1]}` and `GapP^{#P} = GapP^{#P[1]}`).
- `Papers/arxiv_2507_04110/QueriesAndWitnesses.lean`: single-query `C_=P` reductions, Corollary 6.4, Theorem 2.4(4)–(5), and non-degenerate non-vacuity witnesses.

## Mapping of Source Items

Item numbers follow the compiled `lipics-v2021` (`numberwithinsect`) shared section counter in the source preprint.

| Paper item | Lean declaration(s) in `Papers.arxiv_2507_04110` |
| :--- | :--- |
| Definition 2.1 (`#P`, `GapP`, `GapP_+`, `SpanP`, `TotP`) | `Cslib.Complexity.SharpP`, `Cslib.Complexity.GapP`, `GapPPos`, `SpanP`, `TotP` |
| Definition 2.2 (`NP`, `UP`, `SPP`, `C_=P`, `PP`) | `Cslib.Complexity.NP`, `UP`, `SPP`, `CeqP`, `PP` |
| Proposition 2.3 | `Proposition_rel_bas` |
| Theorem 2.4(1)–(5) | `SharpP_eq_TotP_iff_P_eq_NP`, `SpanP_eq_SharpP_iff_NP_eq_UP`, `SpanP_subset_GapP_iff_NP_subset_SPP`, `GapPPos_subset_SpanP_imp_PH_eq_SigmaP_two`, `SharpP_eq_GapPPos_imp_PH_eq_SigmaP_two` |
| Lemma 2.5 | `mem_NP_iff_exists_SpanP_indicator`, `mem_NPWithOracle_iff_exists_SpanPWithOracle_indicator` |
| Proposition 2.6 | `FPWithFuncOracleQueries_one_eq_chain`, `FPPosWithFuncOracleQueries_one_eq_chain` |
| Definition 2.7 (`NPSV_t`, `UPSV_t`) | `NPSVt`, `UPSVt` |
| Proposition 2.8 | `NPSVt_eq_iUnion_FPWithOracle`, `UPSVt_eq_iUnion_FPWithOracle`, `NPSVt_eq_iUnion_FPPosWithOracle`, `UPSVt_eq_iUnion_FPPosWithOracle` |
| Definition 3.1 (`Low`, `Low_f`) | `LowLang`, `LowFunc` |
| Theorem 3.2 (`Low(C)` for 5 classes) | `LowLang_counting_classes` |
| Theorem 3.3 (`Low_f(C)` for 5 classes) | `LowFunc_counting_classes`, `LowFunc_counting_classes_decoder` |
| Proposition 4.1 | `UPSVt_subset_TotP_iff` |
| Proposition 4.2(1)–(3) | `NPSVt_subset_TotP_iff`, `NPSVt_subset_SharpP_iff`, `NPSVt_subset_GapPPos_iff` |
| Proposition 4.3 | `in_UPSVt_tfae` |
| Proposition 4.4 | `in_NPSVt_tfae` |
| Theorem 5.1 (`#P`) | `Theorem_fp_sp` |
| Theorem 5.2 (`SpanP`) | `Theorem_fp_span` |
| Theorem 5.3 (`GapP`) | `Theorem_fp_gapp` |
| Theorem 5.4 (`GapP_+`) | `Theorem_fp_gapp_pos` |
| Theorem 5.5 (`TotP`) | `Theorem_fp_totp` |
| Lemma 6.1 | `Lemma_comp_sp`, `Lemma_comp_sp_pos` |
| Corollary 6.2 | `Corollary_comp_sev`, `Corollary_comp_sev_pos` |
| Proposition 6.3 | `SharpPWithFuncOracle_SharpP_eq_queries_one`, `GapPWithFuncOracle_SharpP_eq_queries_one` |
| Corollary 6.4(1)–(2) | `Corollary_np_oracle_chain`, `Corollary_pp_oracle_chain` |
