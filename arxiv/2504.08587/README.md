# Graph Shadows and Edge-Regular Graphs (`arXiv:2504.08587`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jared DeLeo, *Graph Shadows and Edge-Regular Graphs* (`arXiv:2504.08587`, April 11, 2025).

## Formalization Notes

The notes below record the four statement discrepancies encountered while formalizing Jared DeLeo, *Graph Shadows and Edge-Regular Graphs* (`arXiv:2504.08587`, dated April 11, 2025). Each item is paired with a compiling genuine-carrier counterexample in [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) and a sharp amended theorem proved under standard Lean axioms.

### 1. Zero-distance shadow edge-regularity in the edgeless case (Corollary 2.1)

- **Source location**: Section 2, Corollary 2.1 (`main.tex`, lines 105–107).
- **Source statement**: For $G \in ER(n, d, \lambda)$ and $m > 1$, $D_m^0(G)$ is edge-regular if and only if $m - 2 = \lambda$, in which case $D_m^0(G) \in ER(mn, m - 1 + d, m - 2) = ER(mn, m - 1 + d, \lambda)$.
- **Note**: When $d = 0$ ($G$ has no edges), $G \in ER(n, 0, \lambda)$ holds vacuously for every $\lambda \ge 0$, whereas $D_m^0(G) \cong G \square K_m$ is a disjoint union of $n$ cliques $K_m$ and belongs to $ER(mn, m - 1, m - 2)$ regardless of $\lambda$.
- **Counterexample**: The edgeless $2$-vertex graph `(⊥ : SimpleGraph (Fin 2))` belongs to `ER(2, 0, 1)` (`isEdgeRegularWith_bot_fin_two`), yet with $m = 2 > 1$ (`2 - 2 ≠ 1`), `shadowGraph (⊥ : SimpleGraph (Fin 2)) 2 0` belongs to `ER(4, 1, 0)` and is edge-regular (`erratum_corZeroShadow_counterexample`).
- **Formalization**: Adding $0 < d$ restores the source equivalence (`isEdgeRegular_shadowGraph_zero_iff_of_pos_deg`); unconditionally for $G \in ER(n, d, \lambda)$ and $1 < m$, edge-regularity holds iff $d = 0 \lor m - 2 = \lambda$ (`isEdgeRegular_shadowGraph_zero_iff`).

### 2. Boundary case $m = 1$ and diagonal Condition 4 in Theorem 2.2

- **Source location**: Section 2, Theorem 2.2 (`main.tex`, lines 138–169).
- **Source statement**: Assumes $m, x \ge 1$ and $G$ simple and connected, characterizing $D_m^x(G) \in ER(mn, d'_x, \lambda'_x)$ via Conditions 1–3 and $D_m^x(G) \in SR(mn, d'_x, \lambda'_x, \mu'_x)$ via Conditions 1–5, where Condition 4 quantifies over all $u, v \in V(G)$ with $u \not\sim v$.
- **Discrepancies**:
  1. *Boundary $m = 1$ in Parts 2 and 3*: Although the theorem states $m \ge 1$, the proofs of Conditions 3 and 5 partition the remaining $(m - 2)$ copies of $G$, and at $m = 1$ there are no cross-copy edges or non-edges in $D_1^x(G) \cong G$. For connected `cycleGraph 5` with $m = 1, x = 2$, `shadowGraph (cycleGraph 5) 1 2` belongs to `ER(5, 2, 0)` and `SR(5, 2, 0, 1)`, whereas Conditions 3 and 5 fail under both natural-number and integer subtraction (`erratum_charShadow_m_one_part2_counterexample`, `erratum_charShadow_m_one_part3_counterexample`, `erratum_charShadow_m_one_int_counterexample`).
  2. *Omission of $u \neq v$ in Condition 4*: Because $G$ is simple (loopless), $v \not\sim v$ holds for every $v \in V(G)$. Evaluating Condition 4 at $u = v$ collapses its left-hand side to Condition 1 (`card_commonNeighbors_self_add_mul_ncard`), forcing $\mu'_x = d'_x$ (`eq_of_cond1_of_cond4_without_ne`). On the connected graph `(⊤ : SimpleGraph (Fin 3))` at $(m, x) = (2, 2)$, `shadowGraph (⊤ : SimpleGraph (Fin 3)) 2 2` is strongly regular in `SR(6, 2, 1, 0)`, yet Condition 4 without $u \ne v$ fails at $u = v = 0$ (`2 ≠ 0`; `erratum_charShadow_cond4_without_ne_counterexample`, `erratum_charShadow_cond4_without_ne_no_params`).
- **Formalization**: Restricting Parts 2 and 3 to $m \ge 2$ (`isEdgeRegularWith_shadowGraph_iff`, `isSRGWith_shadowGraph_iff`, handling $m = 1$ separately via `isEdgeRegularWith_shadowGraph_one_iff` and `isSRGWith_shadowGraph_one_iff`) and restricting Condition 4 to distinct pairs $u \ne v$ yields valid equivalences (without even needing $G$ connected or $x \ge 1$).

### 3. Omitted lower bound $m \ge 2$ in Theorem 3.1

- **Source location**: Section 3, Theorem 3.1 (`main.tex`, lines 211–260; proof line 222 explicitly writes `where m ≥ 1`).
- **Source statement**: Characterizes edge-regularity of $D_m^X(G)$ for $G \in ER(n, d, \lambda)$ via Conditions 1–3 without stating $m \ge 2$, and the proof treats $m \ge 1$.
- **Note**: At $m = 1$, $D_1^X(G) \cong G$ has no cross-copy edges, so Condition 3 does not constrain edge-regularity. For `cycleGraph 5 ∈ ER(5, 2, 0)` with $X = \{2\}$ (`∀ k ∈ X, 1 ≤ k`) and $m = 1$, `multiShadowGraph (cycleGraph 5) 1 {2}` belongs to `ER(5, 2, 0)` while Condition 3 fails over both `ℕ` and `ℤ` (`erratum_charMultShadowER_m_one_counterexample`). (Separately, `erratum_charMultShadowER_deg_zero_zero_mem_counterexample` shows that the standing restriction $1 \le x_i$ from Definition 3.1 is also necessary when $d = 0$.)
- **Formalization**: Imposing $1 < m$ together with the standing distance hypothesis `∀ k ∈ X, 1 ≤ k` (or $0 < d$) restores the characterization (`isEdgeRegular_multiShadowGraph_iff`, `isEdgeRegular_multiShadowGraph_iff_of_pos_deg`).

### 4. Self-indexed generalized shadow $D_m^1(G, G)$ (Corollary 4.1)

- **Source location**: Section 4, Corollary 4.1 (`main.tex`, lines 309–314).
- **Source statement**: Claims that for every $G \in ER(n, d, \lambda)$, $D_m(G, G)$ ($x = 1$, $m = |V(G)| = n$) is edge-regular, asserting that Condition 3 of Theorem 4.1 is trivially met when $x = 1$.
- **Note**: When $x = 1$, adjacent vertices in the same copy share $\lambda + d\lambda$ common neighbors (Condition 2), whereas adjacent vertices in adjacent copies correspond to $w \in N^1(v)$ (so $v \sim w$) and share $|N(v) \cap N(w)| + |N(v) \cap N(w)| + \lambda |N(v) \cap N(w)| = 2\lambda + \lambda^2$ common neighbors (Condition 3). These values agree for all pairs only when $d = 0$, $\lambda = 0$, or $d = \lambda + 1$.
- **Counterexample**: The connected octahedron graph `completeEquipartiteGraph 3 2` ($K_{2,2,2}$) belongs to `ER(6, 4, 2)` (`0 < 4`, `0 < 2`, `4 ≠ 2 + 1`). In `genShadowGraph G G 1`, same-copy adjacent vertices share $10$ common neighbors whereas cross-copy adjacent vertices share $8$ common neighbors (`erratum_corGeneralizedShadowERGG_commonNeighbors_discrepancy`, `erratum_corGeneralizedShadowERGG_counterexample`), so `genShadowGraph G G 1` is not edge-regular.
- **Formalization**: For $G \in ER(n, d, \lambda)$, `genShadowGraph G G 1` is edge-regular if and only if $d = 0 \lor \lambda = 0 \lor d = \lambda + 1$ (`isEdgeRegular_genShadowGraph_self_one_iff`), with explicit `IsEdgeRegularWith` parameters proved in each case (`isEdgeRegularWith_genShadowGraph_self_one_of_deg_zero`, `isEdgeRegularWith_genShadowGraph_self_one_of_triFree`, and `isEdgeRegularWith_genShadowGraph_self_one_of_deg_eq_succ`).

## Source & Attribution

- **Title**: *Graph shadows and edge-regular graphs*
- **Author(s)**: Jared DeLeo
- **Copyright**: Copyright © 2025 Jared DeLeo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.08587 (`arXiv:2504.08587v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Version**: Targets `arXiv:2504.08587` (dated April 11, 2025; arXiv updated April 14, 2025).
- **Axioms**: Every definition, theorem, corollary, figure example, and counterexample in `Papers/arxiv_2504_08587/` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open conjectures assumed.
- **Coverage**: Formalizes every definition, theorem, proposition, corollary, concrete text/figure example (`D_3^2(C_4)`, `D_2^2(C_5)`, `D_3^0(K_3)`, `D_2^2(P_3) ≃g C_6`, `D_2^{1,2}(P_4)`, `D_4^1(P_3, C_4)`), and strong-regularity remark in `main.tex`, together with adjusted formulations and genuine-carrier counterexamples for the four statement discrepancies recorded in `## Formalization Notes`.
- **Shared Carriers**: Built on canonical `SimpleGraph`, `SimpleGraph.boxProd`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.IsSRGWith`, `SimpleGraph.IsEdgeRegularWith`, `SimpleGraph.IsEdgeRegular`, `SimpleGraph.IsStronglyRegular`, and `SimpleGraph.distSphereFinset` from `Mathlib` and `PaperLib`.

## Module Overview

- [`Papers/arxiv_2504_08587.lean`](Papers/arxiv_2504_08587/) — Root module re-exporting all six formalization leaves.
- [`Defs.lean`](Papers/arxiv_2504_08587/Defs.lean) — Definitions of `genShadowGraph`, `shadowGraph`, and `multiShadowGraph`, graph-isomorphism invariance, `m = 1` and `x = 0` (`G □ ⊤`) identifications, and exact degree and common-neighbor counting formulas.
- [`ShadowER.lean`](Papers/arxiv_2504_08587/ShadowER.lean) — Edge-regularity characterizations for `shadowGraph G m x` of an edge-regular graph `G`, preservation at `x = 1`, and complete `x = 0` analysis (Corollary 2.1).
- [`StrongShadow.lean`](Papers/arxiv_2504_08587/StrongShadow.lean) — Regularity, edge-regularity, and strong regularity characterizations for `shadowGraph G m x` of arbitrary finite simple graphs (Theorem 2.2), plus Condition 4 diagonal analysis.
- [`MultiAndGen.lean`](Papers/arxiv_2504_08587/MultiAndGen.lean) — Edge-regularity characterizations for `multiShadowGraph G m X` (Theorem 3.1) and `genShadowGraph G G x` (Theorem 4.1), together with the sharp `x = 1` equivalence `d = 0 ∨ l = 0 ∨ d = l + 1` (Corollary 4.1).
- [`CycleShadow.lean`](Papers/arxiv_2504_08587/CycleShadow.lean) — Edge-regularity of `cycleGraph n`, distance-sphere and sphere-intersection counting on cycles, `toNat_radius_cycleGraph`, and the full edge-regularity classification of `shadowGraph (cycleGraph n) m x`.
- [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) — Concrete figure and text examples, non-trivial strongly regular shadow witnesses, and compiling counterexamples for the source discrepancies in `## Formalization Notes`.

## Source Correspondence

| Source item (`main.tex`) | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| `ER(n, d, λ)`, `SR(n, d, λ, μ)` (Section 1) | `SimpleGraph.IsEdgeRegularWith`, `SimpleGraph.IsSRGWith` | Upstream `PaperLib` / `Mathlib` |
| Definition 2.1 ($D_m^x(G)$) | `shadowGraph`, `shadowGraphCongr`, `shadowGraphOneIso` | [`Defs.lean`](Papers/arxiv_2504_08587/Defs.lean) |
| Figure 1 ($D_3^2(C_4) \in ER(12, 4, 0)$) | `isEdgeRegularWith_shadowGraph_cycleGraph_four_three_two` | [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) |
| Theorem 2.1 | `isEdgeRegular_shadowGraph_iff_of_pos`, `isEdgeRegularWith_shadowGraph_iff_of_isEdgeRegularWith` | [`ShadowER.lean`](Papers/arxiv_2504_08587/ShadowER.lean) |
| Remark ($x = 1$, Section 2) | `isEdgeRegularWith_shadowGraph_one`, `isEdgeRegular_shadowGraph_one_of_isEdgeRegular` | [`ShadowER.lean`](Papers/arxiv_2504_08587/ShadowER.lean) |
| Figure 2 ($D_2^2(C_5) \notin ER$) | `not_isEdgeRegular_shadowGraph_cycleGraph_five_two_two`, `not_cond3_shadowGraph_cycleGraph_five_two_two` | [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) |
| Proposition 2.1 ($D_m^0(G) \cong G \square K_m$) | `shadowGraph_zero_eq_boxProd`, `shadowGraphZeroIsoBoxProd` | [`Defs.lean`](Papers/arxiv_2504_08587/Defs.lean) |
| Corollary 2.1 | `isRegularOfDegree_shadowGraph_zero`, `isEdgeRegular_shadowGraph_zero_iff`, `isEdgeRegular_shadowGraph_zero_iff_of_pos_deg` | [`ShadowER.lean`](Papers/arxiv_2504_08587/ShadowER.lean) |
| Remark ($x = 0$ conditions, Section 2) | `shadowGraph_zero_conditions_iff`, `isEdgeRegular_shadowGraph_zero_char_iff` | [`ShadowER.lean`](Papers/arxiv_2504_08587/ShadowER.lean) |
| Corollary 2.2 ($r(C_n) = \lfloor n / 2 \rfloor$ & Cycle Shadows) | `toNat_radius_cycleGraph`, `isEdgeRegular_shadowGraph_cycleGraph_iff`, `isEdgeRegularWith_shadowGraph_cycleGraph` | [`CycleShadow.lean`](Papers/arxiv_2504_08587/CycleShadow.lean) |
| Figure 3 ($D_3^0(K_3) \in ER(9, 4, 1)$) | `isEdgeRegularWith_shadowGraph_top_fin_three_three_zero` | [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) |
| Theorem 2.2 | `isRegularOfDegree_shadowGraph_iff`, `isEdgeRegularWith_shadowGraph_iff`, `isSRGWith_shadowGraph_iff`, `isStronglyRegular_shadowGraph_iff` | [`StrongShadow.lean`](Papers/arxiv_2504_08587/StrongShadow.lean) |
| Figure 4 ($D_2^2(P_3) \cong C_6$) & SRG remark | `shadowGraphTwoTwoPathThreeIsoCycleSix`, `isSRGWith_shadowGraph_cycleGraph_four_two_one`, `not_isStronglyRegular_shadowGraph_cycleGraph_five_two_one` | [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) |
| Definition 3.1 ($D_m^X(G)$) | `multiShadowGraph`, `multiShadowGraph_singleton`, `multiShadowGraphCongr` | [`Defs.lean`](Papers/arxiv_2504_08587/Defs.lean) |
| Theorem 3.1 | `isEdgeRegular_multiShadowGraph_iff`, `isEdgeRegularWith_multiShadowGraph_iff` | [`MultiAndGen.lean`](Papers/arxiv_2504_08587/MultiAndGen.lean) |
| Figure 5 ($D_2^{1,2}(P_4)$) | `degree_multiShadowGraph_pathGraph_four_zero`, `not_isEdgeRegular_multiShadowGraph_pathGraph_four` | [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) |
| Definition 4.1 ($D_m^x(G, H)$) & ordering remark | `genShadowGraph`, `genShadowGraphPermH`, `genShadowGraph_top_fin` | [`Defs.lean`](Papers/arxiv_2504_08587/Defs.lean) |
| Figure 6 ($D_4^1(P_3, C_4)$) | `degree_genShadowGraph_pathGraph_three_cycleGraph_four_zero`, `not_isEdgeRegular_genShadowGraph_pathGraph_three_cycleGraph_four` | [`ErrataAndWitnesses.lean`](Papers/arxiv_2504_08587/ErrataAndWitnesses.lean) |
| Theorem 4.1 | `isEdgeRegular_genShadowGraph_self_iff`, `isEdgeRegularWith_genShadowGraph_self_iff` | [`MultiAndGen.lean`](Papers/arxiv_2504_08587/MultiAndGen.lean) |
| Corollary 4.1 | `isEdgeRegular_genShadowGraph_self_one_iff`, `isEdgeRegularWith_genShadowGraph_self_one_of_triFree`, `isEdgeRegularWith_genShadowGraph_self_one_of_deg_eq_succ` | [`MultiAndGen.lean`](Papers/arxiv_2504_08587/MultiAndGen.lean) |
