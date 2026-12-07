# Lean 4 Formalization of `arXiv:2503.04772`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical definitions, state-graph exploration
algorithm, tactic-template standardization properties, and concrete Lean examples from
David S. Yin and Jing Gao, *Generating Millions Of Lean Theorems With Proofs By Exploring
State Transition Graphs* (`arXiv:2503.04772`, `main.tex`).

## Source & Attribution

- **Title**: *Generating Millions Of Lean Theorems With Proofs By Exploring State Transition Graphs*
- **Author(s)**: David Yin, Jing Gao
- **Copyright**: Copyright © 2025 David Yin, Jing Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04772 (`arXiv:2503.04772v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint introduces **LeanNavigator**, a dataset-generation system for automated
theorem proving in Lean, and contains prose definitions, an exploration algorithm
(Algorithm 1: `ExploreStates`), concrete illustrative Lean theorems, and empirical benchmarks
rather than numbered theorem-proof environments. This formalization proves all mathematical
and algorithmic properties of the paper's definitions and concrete examples entirely under
standard Lean axioms:

- **State transition graph model** built on `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`):
  directed tactic transitions, collapsing all `ProofFinished` nodes into a single terminal node,
  provability, `ℕ∞` proof distance, depth-`8` dataset filtering, and lexicographic
  shortest-proof selection (minimum tactic count, tie-broken by total tactic string length).
- **Tactic templates** (§3.3): canonical first-appearance variable indexing (`{var0}`, `{var1}`,
  ...), `{hypothesis}`/`{unknown}` placeholders, α-renaming and embedding invariance, exact
  combinatorial instantiation count `|V|^m · |H|^h`, round-trip completeness, and top-`200`
  truncation.
- **Algorithm 1 (`ExploreStates`)** (§3.4): executable formalization with monotonic `state_idx`
  priority queue, proof of FIFO / breadth-first dequeue equivalence, edge and prefix-path
  soundness, subgraph proof soundness, explicit `200,000`-transition budget bound, connection
  to `Cslib.Reachability.search` (`CslibFrontier.Algorithms.Reachability.BreadthFirst`), and
  cycle-revisiting behavior explaining the transition budget.
- **Concrete Lean & math examples**: every Lean theorem and mathematical identity appearing
  in Figure 1 and Sections 2–4, including Mathlib's `GaussianInt.natAbs_norm_mod_lt` and the
  telescoping MiniF2F product identity, together with non-degenerate intended-domain witnesses
  instantiating the Figure 2 state graph and depth-`8` boundary.

Empirical experiments—contrastive neural embedding training (GPTNeo-350M), FAISS index timing,
flan-t5 / ReProver fine-tuning, and benchmark pass-rate measurements (Section 3.3 training
details and Section 4.1–4.3 Tables 2–4)—are outside formal proof scope.

## Modules & Source Correspondence

| Module | Source reference (`main.tex`) | Key declarations (`namespace Papers.arxiv_2503_04772`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2503_04772/StateGraph.lean` | §1 (`L64`), §3.1–3.2 (`L143–231`), §3.4 (`L248–258, L313`) | `ProofStateGraph`, `ProofStateGraph.CollapsedNode`, `ProofStateGraph.collapsedLTS`, `ProofStateGraph.hasProof_iff_collapsed_mtr`, `ProofStateGraph.isProvable_iff_collapsed_canReach`, `ProofStateGraph.proofDistance_lt_top_iff_isProvable`, `ProofStateGraph.inDataset_iff_proofDistance_le`, `ProofStateGraph.exists_isOptimalProof`, `ProofStateGraph.isOptimalProof_length_eq_proofDistance`, `ProofStateGraph.isOptimalProof_suffix`, `leanNavigatorMaxDepth` |
| `Papers/arxiv_2503_04772/TacticTemplate.lean` | §3.3 (`L233–246`) | `TacticToken`, `TemplateToken`, `abstractTactic`, `abstractTactic_rename_eq`, `templateEmbed_rename_eq`, `allInstantiations`, `allInstantiations_length`, `mem_allInstantiations_of_abstract`, `cappedInstantiations`, `cappedInstantiations_length_le`, `leanNavigatorMaxTemplates`, `leanNavigatorMaxGeneratedTactics` |
| `Papers/arxiv_2503_04772/ExploreStates.lean` | §3.4 (`L258–314`), Algorithm 1 (`L263–307`) | `TacticEngine`, `QueueEntry`, `EdgeRecord`, `ExplorationRun`, `popMinPriority_eq_head_of_sorted`, `TacticEngine.exploreStates`, `TacticEngine.exploreStates_sorted_prio`, `TacticEngine.exploreStates_transitions_le`, `TacticEngine.exploreStates_sound_edges`, `TacticEngine.exploredGraph_hasProof_sound`, `TacticEngine.canReach_of_mem_bfs_search`, `TacticEngine.mem_bfs_search_iff_canReach_of_complete`, `exploreStates_cycle_revisits`, `leanNavigatorMaxTransitions` |
| `Papers/arxiv_2503_04772/PaperExamples.lean` | Fig. 1 (`L56`), §2.1 (`L87`), §2.3 (`L126–130`), §3.1 (`L151–153, L186–188`), §3.2 (`L201–222`), §4 (`L323–342`) | `fig1_inter_subset_inter`, `sec2_1_real_mul_assoc`, `sec2_3_group_mul_one`, `sec3_1_my_mul_comm_assoc`, `sec3_1_sq_of_eq_add`, `sec3_2_mul_inv_rev`, `sec3_2_mul_inv_rev_derived`, `sec4_gaussianInt_natAbs_norm_mod_lt`, `sec4_telescoping_sq_product`, `sec4_minif2f_product_identity`, `sec4_minif2f_literal_typo_ne`, `fig2_two_finished_collapse`, `fig2_deadEnd_not_provable`, `fig2_optimal_proof_witness`, `fig2_exploreStates_discovers_proofs`, `depthChain_boundary_eight_vs_nine`, `sec3_3_mul_comm_template_eq` |
| `Papers/arxiv_2503_04772.lean` | Umbrella re-export | Re-exports all four modules above. |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.CanReach`, `Cslib.LTS.IsTerminal`, `Cslib.LTS.Deterministic` (`Cslib.Foundations.Semantics.LTS.Basic`).
- **`CslibFrontier`**: `Cslib.Reachability.search`, `Cslib.Reachability.reflTransGen_of_mem_search`, `Cslib.Reachability.mem_search_iff` (`CslibFrontier.Algorithms.Reachability.BreadthFirst`).
- **`Mathlib`**: `GaussianInt`, `GaussianInt.natAbs_norm_mod_lt` (`Mathlib.NumberTheory.Zsqrtd.GaussianInt`); `ENat` (`ℕ∞`, `Mathlib.Data.ENat.Lattice`); `Lex` (`ℕ ×ₗ ℕ`, `Mathlib.Order.Prod.Lex.Basic`); `Finset.prod_range_succ` (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`).

## Formalization Notes

1. **Section 4 MiniF2F product misprint (`main.tex:338`, `arXiv:2503.04772`):** In the quoted
   competition problem on line 338, the third factor is printed as `(2^4 * 3^4)` rather than
   `(2^4 + 3^4)`, whereas the surrounding text on line 342 explains solving the telescoping
   difference-of-squares product by multiplying by `(3 - 2) = 1`. The intended identity with
   `+` is proved in `Papers.arxiv_2503_04772.sec4_minif2f_product_identity` (as an instance
   of `Papers.arxiv_2503_04772.sec4_telescoping_sq_product`), and
   `Papers.arxiv_2503_04772.sec4_minif2f_literal_typo_ne` verifies that the literal printed
   product with `*` is distinct from `3^128 - 2^128`.
2. **Section 3.2 Example 2 tactic trace (`main.tex:212–222`, `arXiv:2503.04772`):** The
   printed ten-step rewrite trace in Example 2 applies `rw [one_mul (b⁻¹ * a⁻¹)]` followed
   immediately by `rw [← one_mul (b⁻¹ * a⁻¹)]` before `rw [mul_assoc]`. The generated
   mathematical statement `(a * b)⁻¹ = (a * b)⁻¹ * (a * b) * (b⁻¹ * a⁻¹)` itself holds
   unconditionally in any group and is proved directly in
   `Papers.arxiv_2503_04772.sec3_2_mul_inv_rev_derived`.
3. **Algorithm 1 cycle handling (`main.tex:301–305, 313`, `arXiv:2503.04772`):** Because
   Algorithm 1 pushes every non-`ProofFinished` successor into the priority queue without a
   visited-state guard, the explicit transition limit (`200,000` transitions in `main.tex:313`)
   is required for termination on graphs containing cycles. This behavior is captured in
   `Papers.arxiv_2503_04772.exploreStates_cycle_revisits`, while finite-component
   deduplicated BFS completeness is separately established via `Cslib.Reachability.search` in
   `Papers.arxiv_2503_04772.TacticEngine.mem_bfs_search_iff_canReach_of_complete`.
