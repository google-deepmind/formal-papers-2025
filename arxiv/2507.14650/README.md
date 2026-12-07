# A Proof System with Causal Labels (Part I): checking Individual Fairness and Intersectionality

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Leonardo Ceragioli and Giuseppe Primiero, *"A Proof System with Causal Labels (Part I): checking Individual Fairness and Intersectionality"* (`arXiv:2507.14650`).

Every compiled definition, observation, table, equation, graphical criterion, and worked example in the source paper is formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional proof of Pearl's Global Markov / d-separation soundness theorem for finite causal Bayesian networks, soundness and completeness of the repaired causal-label path calculus, and an end-to-end certification theorem from causal Weakening* to intersectional Individual Fairness. See [Formalization Notes](#formalization-notes) below for three minor technical discrepancies identified in Table 2 and Equation (4) together with compiling counterexamples and sharp repairs.

## Source & Attribution

- **Title**: *A Proof System with Causal Labels (Part I): checking Individual Fairness and Intersectionality*
- **Author(s)**: Leonardo Ceragioli, Giuseppe Primiero
- **Copyright**: Copyright © 2025 Leonardo Ceragioli, Giuseppe Primiero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14650 (`arXiv:2507.14650v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers.arxiv_2507_14650` (`Papers/arxiv_2507_14650.lean`): top-level entry point re-exporting all five submodules.
- `Papers.arxiv_2507_14650.Classifiers` (`Papers/arxiv_2507_14650/Classifiers.lean`): data points (`Σ`), probabilistic classifiers, atomic **TNDPQ** ground sequents (Eq. 1), Individual Fairness (Definition 2.1), Fairness through Unawareness (Definition 2.2), Table 1's 680-point empirical dataset, Observation 2.1 (failure of intersectionality for IF, plus its multi-attribute generalization from footnote 2), restricted Weakening (Rule 2), and Conditional Independence (Definition 3.1).
- `Papers.arxiv_2507_14650.CausalGraph` (`Papers/arxiv_2507_14650/CausalGraph.lean`): causal graphs (Definition 3.2) over Mathlib's `Digraph` and Cslib's `Relation.Acyclic`, elementary chain/fork/collider blocking criteria (Figure 1), Pearl's d-separation, and equivalence of walk-level and simple-path d-separation in DAGs.
- `Papers.arxiv_2507_14650.Markov` (`Papers/arxiv_2507_14650/Markov.lean`): finite causal Bayesian networks (`CausalModel`), sink-peeling normalization, ancestral marginalization, Lauritzen–Dawid–Larsen–Leimer moral-graph separation, and Pearl's Global Markov / d-separation soundness theorem.
- `Papers.arxiv_2507_14650.CausalCalculus` (`Papers/arxiv_2507_14650/CausalCalculus.lean`): mediate causality (`▶^N`), literal Table 2 path rules and Weakening* (Equations 3–4), minimal soundness repair (`SymPathDeriv` / `SymWeakeningCond`), complete edge-overlapping repair (`ExactPathDeriv` / `ExactWeakeningCond`), soundness and completeness for d-separation, semantic soundness of extended **TNDPQ**, and end-to-end certification of intersectional Individual Fairness.
- `Papers.arxiv_2507_14650.Examples` (`Papers/arxiv_2507_14650/Examples.lean`): compiling counterexamples for the Table 2 and Equation (4) formalization notes, full formalization of Figure 2 (`fig:path`), and full formalization of Figure 3 (`fig:loan`) with a strictly positive binary causal Bayesian network achieving `P(Loan = yes | Age, GAI) = 3/5 = 0.60`.

## Main Results

All declarations live in `namespace Papers.arxiv_2507_14650`.

| Paper Item (`main.tex`) | Lean Declaration(s) |
|---|---|
| Data points `Σ`, classifiers, Eq. (1) (`main.tex:193-218`) | `DataPoint`, `dataPointEquivJudgmentSets`, `Classifier`, `GroundSequent` |
| Table 1 (`tab:IFInter`, `main.tex:232-258`) | `table1JointPMF`, `table1Classifier`, `table1Classifier_onlyA1`, `table1Classifier_onlyA2`, `table1Classifier_both_ff`, `table1Classifier_both_ft` |
| Definition 2.1 — Individual Fairness (`def:IF`, `main.tex:263-272`) | `IndividuallyFair`, `individuallyFair_iff_groundSequent` |
| Definition 2.2 — Fairness through Unawareness (`main.tex:276-285`) | `IntensionalClassifier`, `FairThroughUnawareness`, `FairThroughUnawarenessSet`, `ftu_intersectional`, `ftu_union`, `ftu_implies_individuallyFair`, `ftu_is_intensional` |
| Observation 2.1 — Intersectionality fails for IF (`main.tex:286,289-319`) | `table1_observation_intersectionality_fails`, `observation_intersectionality_fails_for_IF` |
| Restricted Weakening (Rule 2, `rule:Weak1`, `main.tex:328-336`) | `WeakeningValid`, `weakeningValid_iff_groundSequent`, `weakening_implies_individuallyFair_singleton`, `weakening_implies_intersectional_IF` |
| Definition 3.1 — Conditional Independence (`main.tex:350-355`) | `CondIndepEvent`, `empiricalClassifier_weakening_iff_condIndep`, `CausalModel.CondIndepGiven` |
| Definition 3.2 — Causal Graph & d-separation (`main.tex:366-381`) | `CausalGraph`, `CausalGraph.DSeparated`, `CausalGraph.dSeparated_iff_all_walks_blocked` |
| Figure 1a–c (`fig:causal`, `main.tex:383-441`) | `chainGraph_dSeparated_iff`, `forkGraph_dSeparated_iff`, `colliderGraph_dSeparated_iff` |
| Pearl's Global Markov / d-separation soundness (`main.tex:350-441`) | `CausalGraph.moralAvoiding_not_reachable_of_dSeparated`, `CausalModel.dSeparated_implies_condIndep` |
| Table 2 — Mediate causality & path rules (`tab:Correl`, `main.tex:523-540`) | `MediateCause`, `isDescendant_iff_exists_mediateCause`, `LiteralPathDeriv`, `SymPathDeriv`, `ExactPathDeriv` |
| Equations (3)–(4) — Extended **TNDPQ** & Weakening* (`rule:Weak2`, `main.tex:458-460,546-560`) | `Condition1`, `PathBlockedBy`, `LiteralWeakeningCond`, `SymWeakeningCond`, `ExactWeakeningCond`, `CausalTNDPQDeriv`, `symWeakeningCond_implies_dSeparated`, `symWeakeningCond_implies_condIndep`, `exactWeakeningCond_iff_dSeparated`, `causalTNDPQ_sound`, `causalWeakening_implies_intersectional_IF` |
| Figure 2 (`fig:path`, `main.tex:465-515`) | `fig2Graph`, `fig2_mediate_causes`, `fig2_maximal_paths`, `fig2_not_dSeparated_colliders_open` |
| Figure 3 (`fig:loan`, `main.tex:569-604`) | `loanGraph`, `loan_weakening_admissible`, `loan_not_dSeparated_empty`, `loanModel`, `loanModel_weakening_witness` |

## Formalization Notes

During formalization of `arXiv:2507.14650`, we verified the mathematical core of Sections 1–3 and identified three subtle technical issues in the formal presentation of Table 2 (`tab:Correl`, `main.tex:523-540`) and Equation (4) (`rule:Weak2`, `main.tex:546-560`), along with two minor typographical slips in Definition 2.1. For each issue below, both the literal source formulation and a minimal repair are formalized, accompanied by compiling witnesses under standard Lean axioms:

1. **Missing Reverse Chain / Symmetry rule in Table 2 (soundness of literal Weakening*):**
   In Table 2 (`main.tex:532`), the **Chain** rule `v_i ▷ v_j, v_j ▷ v_k ⊢ v_i ◇^{v_j} v_k` is directional, and neither a **Reverse Chain** rule (`v_k ▷ v_j, v_j ▷ v_i ⊢ v_i ◇^{v_j} v_k`) nor a symmetry rule for `◇` is included. As a result:
   - On the 3-node chain `i → j → k` (`chainGraph`) with `a = k`, `t = i`, and empty context `Z = ∅`, `LiteralWeakeningCond` holds even though `k` and `i` are not d-separated (`literal_table2_unsound_reverse_chain`) and the concrete binary causal model `copyChainModel` violates Conditional Independence with `P(i = true | k = true) = 1 ≠ 1/2 = P(i = true)` (`copyChainModel_not_condIndep`).
   - In Figure 2 itself (`main.tex:469`), the paper asserts `3 ◇^{4} t` from `t → 4 → 3`, which is not derivable in literal Table 2 because `t` has in-degree `0` (`literal_table2_missing_fig2_step`, via `literalPathDeriv_empty_colliders_has_parent`).
   - **Repair:** Adding **Reverse Chain** (`SymPathDeriv`, `SymWeakeningCond`) restores full symmetry (`SymPathDeriv.symm`), makes the Figure 2 derivations go through (`fig2_maximal_paths`), and yields soundness for both d-separation (`symWeakeningCond_implies_dSeparated`) and Conditional Independence (`symWeakeningCond_implies_condIndep`, `causalTNDPQ_sound`, `causalWeakening_implies_intersectional_IF`).

2. **Over-permissive `Transitivity*` side condition in Table 2 (completeness relative to d-separation):**
   Table 2's **Transitivity\*** side condition (`main.tex:525,538`) requires only `i ∈ O ∪ P` and `j ∈ M ∪ N` when composing `x ◇^M_N i` and `j ◇^O_P y`. Because `i` and `j` need not be the boundary vertices adjacent to the endpoints of the two subpaths, this rule can derive spurious composite labels that do not correspond to any unblocked walk in the DAG. On the 6-node DAG `incompleteGraph` (`a → j`, `i → j`, `j → u`, `v → u`, `v → i`, `t → i`) with `Z = {j, u, i}`, vertices `a` and `t` are d-separated by `Z`, yet both `LiteralWeakeningCond` and `SymWeakeningCond` fail (`table2_transitivity_incomplete`).
   - **Repair:** Tracking the two boundary neighbors adjacent to each endpoint so that transitivity glues only along a shared overlapping edge `(j, i)` (`ExactPathDeriv`, `ExactWeakeningCond`) yields both **soundness and completeness** for Pearl's d-separation (`exactWeakeningCond_iff_dSeparated`).

3. **Implicit distinctness `a ≠ t` in Equation (4):**
   Footnote 1 (`main.tex:191`) leaves open whether `t ∈ A ∪ X`, while Conditions 1–2 (`main.tex:556-559`) hold vacuously for `a = t` on an edgeless graph (`condition12_trivial_when_eq`). Requiring `a ≠ t` (tacitly assumed by "two nodes" at `main.tex:376`) eliminates this degenerate case in `SymWeakeningCond` and `ExactWeakeningCond`.

4. **Minor typographical slips in Definition 2.1 (`main.tex:267,272`):**
   Line 267 writes `a_i : α^{1_l}, ..., a_i : α^{n_l}` (with repeated subscript `i` instead of `a_1, ..., a_n`), and line 272 repeats the index `l` on both sides of the biconditional instead of comparing `l` and `m`. The formalization (`IndividuallyFair` and `individuallyFair_iff_groundSequent`) captures the clearly intended mathematical definitions.
