# A Proof System with Causal Labels (Part II): checking Counterfactual Fairness

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Proof System with Causal Labels (Part II): checking Counterfactual Fairness* by Leonardo Ceragioli and Giuseppe Primiero (`arXiv:2507.14655v2`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Proof System with Causal Labels (Part II): checking Counterfactual Fairness*
- **Author(s)**: Leonardo Ceragioli, Giuseppe Primiero
- **Copyright**: Copyright © 2025 Leonardo Ceragioli, Giuseppe Primiero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14655v2 (`arXiv:2507.14655v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the probabilistic classifier semantics, causal graphs, interventions, Counterfactual Fairness (**CF**), labeled natural-deduction proof rules extending **TNDPQ**, and concrete examples from `arXiv:2507.14655v2`. All declarations live under `namespace Papers.arxiv_2507_14655` and reuse canonical upstream carriers from Mathlib (`Digraph`, `Relation.ReflTransGen`, `Relation.TransGen`, `PMF`), Cslib (`Relation.Acyclic`, `Relation.acyclic_le`, `Cslib.Probability.PMF.StatisticallyClose`), and CslibFrontier (`Relation.acyclic_of_rank`, `Relation.reflTransGenFinset`).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2507_14655.Defs` | Atomic judgments, functional sets ($\Sigma^{\mathscr{A}}$, $\Sigma^{\mathscr{X}}$, $\Sigma$), finite `DataPoint`s, `PMF`-valued classifiers, `CausalGraph` (Definition 3.1), immediate/mediate causal relations ($u \triangleright v$, $u \blacktriangleright^M v$), graph interventions, counterfactual Data Points, Counterfactual Fairness (**CF**, Definition 2.1), threshold/statistical **CF**, and Individual Fairness. |
| `Papers.arxiv_2507_14655.CausalGraph` | Decomposition of $\Sigma$ under disjoint protected/unprotected variables (and necessity of disjointness), exact equivalence of intermediate-cause chains (`MediateCauseVia`) with reflexive-transitive closure (`Relation.ReflTransGen`) and `Relation.reflTransGenFinset`, acyclicity and descendant invariance under graph intervention, exogenous preservation, collapse of **CF** to Individual Fairness when no outgoing causal edges exist (§2, footnote 3), and single-value sufficiency on binary targets. |
| `Papers.arxiv_2507_14655.Calculus` | 1-to-1 formalization of the four Table 1 counterfactual rules (`LiteralDerives`), exact characterization and completeness (`literalDerives_empty_iff`, `literalDerives_of_counterfactual`), guarded `▷-Cut` (`GuardedDerives`), maximal-candidate exactness (`maximal_guarded_candidate_iff`), binary-Cut contraction equivalence (`binaryCutDerives_iff_guardedDerives`), and the exact obligation-tracked calculus (`ExactCounterfactualDerives`) proving full soundness and completeness for **CF** verification. |
| `Papers.arxiv_2507_14655.Examples` | Complete formalization of Figure 1, Example 1, and Example 2 (Equations (3)–(5), including the explicit step-by-step Table 1 derivation), compiling counterexamples for the Section 4 formalization notes below, Counterfactual vs. Individual Fairness separation witnesses, and joint non-vacuity on Figure 1. |
| `Papers.arxiv_2507_14655` | Root re-export module. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_14655` |
| :--- | :--- |
| §1 Judgments, $\Sigma^{\mathscr{A}}$, $\Sigma^{\mathscr{X}}$, $\Sigma$, Classifiers (`main.tex:184–207`) | `Judgment`, `IsFunctional`, `ProtectedDataPoints`, `UnprotectedDataPoints`, `DataPoints`, `DataPoint`, `Classifier`, `mem_dataPoints_iff`, `exists_not_isFunctional_mem_dataPoints_of_not_disjoint` |
| §1 Ground sequents (Equation (1), `main.tex:214–217`) | `GroundSequentHolds`, `ClassifierBase`, `AcyclicClassifierBase` |
| §2 Definition 2.1 (Counterfactual Fairness, **CF**, `main.tex:235–237`) & threshold **CF** (`main.tex:478`) | `IsCounterfactuallyFairAtVal`, `IsCounterfactuallyFairAt`, `IsCounterfactuallyFair`, `IsThresholdCounterfactuallyFairAtVal`, `IsStatisticallyCounterfactuallyFairAt`, `isStatisticallyCounterfactuallyFairAt_zero_iff`, `isCounterfactuallyFairAt_of_binary_val` |
| §2 Individual vs. Counterfactual Fairness (`main.tex:239–249`, footnote 3) | `DataPoint.individualCounterpart`, `IsIndividuallyFairAt`, `IsIndividuallyFair`, `isCounterfactuallyFair_iff_isIndividuallyFair_of_no_outgoing`, `fairness_separation_on_fig1` |
| §3 Figure 1 (`main.tex:257–325`) | `LoanVar`, `LoanVal`, `fig1aEdges`, `fig1bEdges`, `fig1aCausalGraph`, `fig1_interveneEdges_eq`, `fig1a_strictDescendant_ms_iff`, `fig1a_mediateCause_ms_iff`, `fig1a_degree_endogenous_and_nonDescendant` |
| §3 Definition 3.1 (Causal Graph, `main.tex:330–335`) & Interventions (`main.tex:342–364`) | `CausalGraph`, `ImmediateCause`, `MediateCause`, `MediateCauseVia`, `exists_mediateCauseVia_iff`, `IsExogenous`, `IsEndogenous`, `interveneDigraph`, `CausalGraph.intervene`, `interveneDigraph_eq_self_of_isExogenous`, `mediateCause_interveneDigraph_iff`, `DataPoint.counterfactual`, `DataPoint.mem_counterfactual_of_isExogenous` |
| §4 Example 1 (`main.tex:398–406`) | `Ex1Var`, `Ex1Val`, `ex1CausalGraph`, `ex1_age_isExogenous`, `ex1_counterfactual_eq`, `ex1_derives_exact`, `ex1_not_exact_cf_and_threshold_cf` |
| §4 Table 1 (`main.tex:408–434`), Completeness (`main.tex:448–451`), Cut contraction (`main.tex:460–475`), & Exact repair (`main.tex:476–478`) | `Intervention`, `LiteralDerives`, `literalDerives_empty_iff`, `literalDerives_of_counterfactual`, `GuardedDerives`, `guardedDerives_empty_iff`, `maximal_guarded_candidate_iff`, `BinaryCutDerives`, `binaryCutDerives_iff_guardedDerives`, `ExactDerives`, `ExactCounterfactualDerives`, `exactCounterfactualDerives_iff`, `exactCounterfactualDerives_cf_iff`, `exactCounterfactualDerives_binary_cf_iff` |
| §4 Example 2 (Equations (3)–(5), `main.tex:480–514`) | `ex2Factual`, `ex2Counterfactual`, `ex2Intervention`, `ex2_counterfactual_eq`, `ex2Classifier`, `ex2_derives_literal_stepwise`, `ex2_derives_exact`, `ex2_satisfies_cf` |

## Formalization Notes

During formalization of the Section 4 proof calculus (`arXiv:2507.14655v2`, Table 1 at `main.tex:408–434` and the converse statement at `main.tex:476`), two subtle statement discrepancies arose between the literal rules of Table 1 and the converse claim that complete erasure of a candidate sequent implies the candidate is the exact counterfactual Data Point:

1. **Subset erasability vs. exact counterfactual identity (`main.tex:476`)**: The four rules in Table 1 (`C-Weakening`, `I-Cut`, `▷-Cut*`, and `v-Cut**`) verify only that every erased judgment belongs to the counterfactual Data Point (`σ₀ ⊆ I.counterfactualJudgments`, proved in `Papers.arxiv_2507_14655.literalDerives_empty_iff`). They do not check that the imposed judgment `a : α` or every retained non-descendant factual judgment is actually present in the candidate. Because partial Data Points in $\Sigma$ may omit variables (`main.tex:193–204`), strict subsets of the counterfactual Data Point are also completely erasable. The compiling theorem `Papers.arxiv_2507_14655.literalDerives_counterexample_subset_unfair` exhibits a counterfactually unfair `PMF`-valued classifier on the Figure 1 domain (`0.60` factual vs. `0.20` true counterfactual) for which the literal Table 1 rules still derive the factual probability `0.60` via the strict subset `{G.: m, MS: div}`.
2. **Missing factual-graph membership condition in `▷-Cut*` (`main.tex:410`)**: Condition `(*)` in Table 1 states only `v_k ≠ a` without requiring `v_i ▷ v_k ∈ ▷'_f`. Consequently, any finite set of edges not entering `a`—including edges absent from the factual causal graph—can be erased. The compiling theorem `Papers.arxiv_2507_14655.literalDerives_counterexample_spurious_edge` demonstrates this on Figure 1 using the acyclic edge set adding `SAT ▷ Loan ∉ fig1aEdges`.

**Repairs formalized alongside the literal calculus**:
- **Literal completeness preserved**: `Papers.arxiv_2507_14655.literalDerives_of_counterfactual` verifies the completeness direction (`main.tex:448–451`) for the exact literal rules of Table 1, and `Papers.arxiv_2507_14655.ex2_derives_literal_stepwise` reproduces the step-by-step Example 2 derivation (`main.tex:497–510`).
- **Guarded `▷-Cut` and maximal-candidate characterization**: `Papers.arxiv_2507_14655.GuardedDerives` adds `(u, v) ∈ I.edges` to `▷-Cut`, proving equivalence with the binary-Cut contraction reading (`binaryCutDerives_iff_guardedDerives`, `main.tex:460–475`) and proving in `maximal_guarded_candidate_iff` that exact counterfactual candidates are characterized as the maximal guarded-erasable candidates.
- **Exact obligation-tracked calculus**: `Papers.arxiv_2507_14655.ExactCounterfactualDerives` tracks discharged edges, retained factual judgments, and the intervention assignment `a : α`, proving full soundness and completeness (`exactCounterfactualDerives_iff`) and exact equivalence with Counterfactual Fairness (`exactCounterfactualDerives_cf_iff`, `exactCounterfactualDerives_binary_cf_iff`), while rejecting both counterexamples above.
