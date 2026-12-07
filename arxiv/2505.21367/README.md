# Proof of the KAMAK tree conjecture (`arXiv:2505.21367`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Proof of the KAMAK tree conjecture* by Micha Christoph and
Raphael Steiner (`arXiv:2505.21367`, `math.CO`), proved unconditionally under standard Lean axioms
with `0` `sorry`s and `0` megatheorems.

## Formalization Notes

All theorem, lemma, corollary, observation, and conjecture statements in `main.tex` hold as stated
under standard combinatorics conventions. During formalization under standard Lean axioms, we
recorded and resolved the following minor proof-level boundary details:

1. **Root-in-$L_r$ boundary case in the proof of Lemma 2.6 (`main.tex` L208–L209,
   `HighInDegreeCleanup.lean`)**:
   - **Paper argument**: For each $r \in R'$, the proof defines $L_r:= \{u \in V(D_r) \mid
     d_{D_r}^+(u) \le d_H^+(u) / 2\}$ and lets $S_r \subseteq D_r$ be the out-arborescence induced
     on vertices reachable from $r$ without using arcs starting in $L_r$. At L208–L209, the proof
     applies Lemma 2.5 to $S_r$, which requires $d_{S_r}^+(r) \ge d' = \lceil d^{1/3} / 4 \rceil$.
   - **Boundary gap**: When $r \in L_r$ (which happens whenever at least half of $r$'s outgoing
     arcs in $H$ already land directly in $R' \setminus \{r\}$), $S_r$ is the single-vertex
     arborescence $V(S_r) = \{r\}$ with $d_{S_r}^+(r) = 0 < d'$, so Lemma 2.5 does not directly
     apply to $S_r$.
   - **Resolution**: In `exists_highInDegree_broomDigraph_subgraph` (`HighInDegreeCleanup.lean`),
     we split on whether $r \in L_r$. When $r \in L_r$, we have $|N_H^+(r) \cap (R' \setminus \{r\})|
     \ge \lfloor d^{1/(7k)} \rfloor$ directly from $r \in R' \subseteq R \subseteq U$, so we select
     a height-$1$ $(k, \lfloor d^{1/(7k)} \rfloor)$-broom (star) directly on $N_H^+(r) \cap
     (R' \setminus \{r\})$. When $r \notin L_r$, $d_{S_r}^+(r) = d_{D_r}^+(r) > d_H^+(r)/2 \ge
     d^{1/3}/4$, so Lemma 2.5 applies verbatim. The theorem statement of Lemma 2.6 is unchanged.

2. **Leaf minimization in the proof of Lemma 3.2 (`main.tex` L273, `TreeEmbedding.lean`)**:
   - **Paper phrasing**: At L273, the proof normalizes $\max_{x \in V(T)} h(x) = 0$ on $|V(T)| \ge 2$
     and says *"Pick a leaf $l$ of $T$ minimizing $h(l)$."*
   - **Clarification**: Here $h(l)$ is minimized *among the leaves* of the underlying tree of $T$
     (not globally over $V(T)$, since the global minimum of $h$ may occur at an internal source, e.g.
     $x_1 \leftarrow s \to x_2$). Since every finite tree on $\ge 2$ vertices has at least two
     distinct leaves (`SimpleGraph.IsTree.exists_ne_and_degree_eq_one`), minimizing $h(l)$ over
     leaves ensures $B := \{x \in V(T) \setminus \{l\} \mid h(x) = 0\} \neq \emptyset$ even when
     $h(l) = 0$. Furthermore, in proper copies (`IsProperCopy`, L265), mapping *every* vertex with
     $h(x) = 0$ (`maxHeightSet T`, not merely `highInDegSet T`) into $R$ ensures $\iota(v) \in R'$
     for $v \in B$ even when $G(T) = \emptyset$.

3. **Explicit standing conventions**:
   - Simple loopless finite host digraphs (`main.tex` L137: $A(D) \subseteq \{(u, v) \in V(D)^2
     \mid u \neq v\}$) are expressed via `D.IsLoopless` on `[Fintype V]` / `Fin n`.
   - Nondegenerate broom parameters $k \ge 1$, $d \ge 1$, and color counts $C \ge 1$ in auxiliary
     lemmas where division by $k$ or $C$ occurs ($\lceil d / k \rceil$, $d^{1/(7k)}$, $\lceil d / C
     \rceil$) are stated explicitly as `1 ≤ k`, `1 ≤ d`, and `1 ≤ C`.

## Source & Attribution

- **Title**: *Proof of the KAMAK tree conjecture*
- **Author(s)**: Micha Christoph, Raphael Steiner
- **Copyright**: Copyright © 2025 Micha Christoph, Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21367 (`arXiv:2505.21367v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & TeX Correspondence

All declarations live inside `namespace Papers.arxiv_2505_21367` and are re-exported by the
umbrella module `Papers/arxiv_2505_21367.lean`:

| Submodule | TeX Section / Item (`main.tex`) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §1 (L110–L127), §2 Defs 2.1, 2.2, 2.7, Remark L156–L157, Lemma 2.3 (L159–L166), §3 Defs (L255) | `IsHeightFunction`, `highInDegSet`, `IsGroundedForest`, `IsGroundedTree`, `IsMaxGroundedTree`, `IsDeltaPlusEnforcible`, `ConjectureKAMAKTree`, `IsOutArborescence`, `IsBalancedOutArborescence`, `IsBroom`, `IsBroomDigraph`, `isBroomDigraph_univ_of_outDegree_eq`, `IsBroomDigraph.outDegree_eq_of_arrowWalk_le`, `HasType`, `IsTyped` |
| `BroomPruning.lean` | §2 Sub-broom degree-pruning & leaf-count properties (used in Lemmas 2.5, 2.6, 2.11) | `IsBalancedOutArborescence.exists_subgraph_of_le`, `IsBroom.exists_subgraph_of_le`, `IsBroomDigraph.exists_subgraph_of_le`, `IsBalancedOutArborescence.ncard_sinks_eq`, `IsBroom.ncard_sinks_le` |
| `LovaszLocalLemma.lean` | §2 Lemma 2.4 (Lovász Local Lemma, L168–L170) & Bernoulli Chernoff/pair bounds (L190–L193) | `lovasz_local_lemma`, `bernoulliProdMeasure`, `indep_mDepends_bernoulliProdMeasure`, `bernoulliProdMeasure_count_le_half_le`, `bernoulliProdMeasure_two_le_count_le` |
| `DegreeToBroom.lean` | §2 Lemma 2.5 (L172–L184) | `exists_broom_subgraph_of_outDegree_ge` |
| `TypedBroom.lean` | §2 Lemma 2.8 (L223–L232), Corollary 2.9 (L234–L236), Lemma 2.10 (L238–L245) | `exists_monochromatic_outArborescence_subgraph`, `exists_monochromatic_broom_subgraph`, `exists_typed_broomDigraph_subgraph` |
| `CleanupHelpers.lean` | §2 Numerical & combinatorial helpers for Lemmas 2.6 & 2.11 (L192–L213, L251–L253) | `lll_exp_term_le_one`, `lll_pair_term_le_one`, `m_le_ceil_div_k`, `leaf_extension_bound`, `cleanup_max_le`, `cleanup_degree_bound`, `exists_pairwiseDisjoint_subsets_card_eq`, `extendBroomAtSinks` |
| `HighInDegreeCleanup.lean` | §2 Lemma 2.6 (L186–L214), Lemma 2.11 (L248–L253) | `exists_highInDegree_broomDigraph_subgraph`, `exists_typed_highInDegree_broomDigraph_subgraph` |
| `TreeEmbedding.lean` | §3 Observation 3.1 (L257–L262) | `sourceSet`, `maxHeightSet`, `isDeltaPlusEnforcible_of_isGroundedTree_of_forall_maxGrounded` |
| `TreeEmbedding.lean` | §3 Proper copy definitions (L263–L267), Lemma 3.2 (L269–L293) | `broomPathVerts`, `IsProperCopy`, `exists_isProperCopy_of_isMaxGroundedTree` |
| `HighGirthBlowup.lean` | §1 Theorem 1.1 (L121–L123) | `isGroundedForest_of_isDeltaPlusEnforcible` |
| `EnforcibleCharacterization.lean` | §1 Conjecture 1.2 (L125–L128), Theorem 1.3 (L129–L131, L296–L298), Corollary 1.4 (L133–L135), §4 bound (L299–L301), concrete witnesses | `groundedTreeThreshold`, `isDeltaPlusEnforcible_of_isGroundedTree`, `isDeltaPlusEnforcible_of_isGroundedForest`, `conjectureKAMAKTree`, `isDeltaPlusEnforcible_iff_isGroundedForest`, `minEnforcingOutDegree`, `exists_const_minEnforcingOutDegree_le`, `inStarThree`, `nonGroundedTreeFive` |

See `## Formalization Notes` for minor boundary-case proof repairs and standing parameter conventions made
explicit during formalization.
