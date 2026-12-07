# Formalization of `arXiv:2508.12804v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*.

## Formalization Notes

**Source**: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, Gang Zhang, *"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*, `arXiv:2508.12804v1`, DOI: [`10.1016/j.disc.2025.114972`](https://doi.org/10.1016/j.disc.2025.114972) (compiled source `d-distance-bipartite.tex`, lines `1–813`).

All counterexamples and sharp amended statements below are formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2508_12804/Errata.lean`](Papers/arxiv_2508_12804/Errata.lean), [`Papers/arxiv_2508_12804/BipartitePartition.lean`](Papers/arxiv_2508_12804/BipartitePartition.lean), [`Papers/arxiv_2508_12804/DiamReductions.lean`](Papers/arxiv_2508_12804/DiamReductions.lean), and [`Papers/arxiv_2508_12804/LeafBoundsPlus.lean`](Papers/arxiv_2508_12804/LeafBoundsPlus.lean).

---

### 1. Corollary 2.2 (`d-distance-bipartite.tex:169–172`): Omitted Connectedness Hypothesis

- **Source statement**: *"Let $d \geq 1$ be an integer. If $G$ is a bipartite graph of order $n \geq d+1$, then $\gamma_d^1(G) \leq \frac{n}{d+1}$."*
- **Note**: Unlike Theorem 2.1 (`L144–147`), which explicitly assumes $G$ is connected, Corollary 2.2 omits connectedness (or requiring each connected component to have order at least $d + 1$). Consequently, disconnected bipartite graphs of order $n \ge d + 1$ with small components can exceed $n / (d + 1)$.
- **Formalized counterexample**: `disconnected_bipartite_counterexample` (`Errata.lean`) proves that for every $d \ge 1$, the disjoint union $G = P_d \sqcup P_2$ (`pathGraph d ⊕g pathGraph 2` on `Fin d ⊕ Fin 2`) is bipartite, disconnected, has order $n = d + 2 \ge d + 1$, satisfies $\gamma_d^1(G) = 2$, and violates $(d + 1)\gamma_d^1(G) \le n$ (and hence $\gamma_d^1(G) \le n / (d + 1)$ in $\mathbb{Q}$).
- **Formalization**: `indepDistDomNum_le_of_connected_isBipartite` and `indepDistDomNum_le_div_of_connected_isBipartite` (`BipartitePartition.lean`), restoring the hypothesis `G.Connected` inherited from Theorem 2.1.

---

### 2. Theorem 4.2, Case 1 (`d-distance-bipartite.tex:631–638`): Sign Typo in Intermediate Leaf Inequality

- **Source statement**: In Case 1 of the proof of Theorem 4.2, lines `631–633` write:
  $$\ell' = |L(T')| \leq \ell - 2(p - 1) + 1 = \ell - 2p - 1,$$
  and propagate $-2p - 1$ into line `638` to obtain $\frac{n + \ell - d(p-1) - p - 3}{d + 2}$.
- **Note**: Algebraically, $\ell - 2(p - 1) + 1 = \ell - 2p + 3$, not $\ell - 2p - 1$ (off by $4$). The stated intermediate bound $\ell' \le \ell - 2p - 1$ fails on valid Case 1 trees, while the final theorem statement (`L558–561`) remains valid.
- **Formalized counterexample**: `case1WitnessTree` and `case1_leaf_typo_counterexample` (`Errata.lean`) construct a concrete $12$-vertex tree for $d = 2$ (spine $0{-}1{-}2{-}3{-}4{-}5{-}6{-}7$ with two pendant $P_2$ branches $2{-}8{-}9$ and $5{-}10{-}11$) satisfying all standing hypotheses of Theorem 4.2 and Case 1 ($\mathrm{diam}(T) = 7 \ge 6$, no $P_3$-support vertex, no $(P_1, P_j)$-support vertex for $j \le 2$, and every child of $v_4 = 3$ has degree $\ge 3$). Here $\ell = 4$, $p = \deg(3) = 2$, and $T' = T - T_3$ has $\ell' = 3 > -1 = \ell - 2p - 1$ in $\mathbb{Z}$ (and $3 > 0$ in $\mathbb{N}$), while attaining equality $\ell' = 3 = \ell - 2p + 3$ in the corrected inequality.
- **Formalization**: `case1_diam_reduction` (`DiamReductions.lean`) establishes the sharp inequality $\ell' + 2(p - 1) \le \ell + 1$ ($\ell' \le \ell - 2p + 3$), which yields $n' + \ell' + (d + 2)(p - 1) \le n + \ell - (d + 1)(p - 1) < n + \ell$ (`trees_add_leafSet_aux` in `LeafBoundsPlus.lean`) since $d \ge 2$ and $p \ge 2$.

---

### 3. Corollary 4.5, Branch 3 (`d-distance-bipartite.tex:703, 706`): Strict Inequality in Exact Arithmetic vs. Floor-Division Sharpness

- **Source statement**: *"If $d \geq 2$, and $T$ is a tree with $\ell$ leaves and of order $n \geq d + \ell$, then $\gamma_d(T) \leq \gamma_d^1(T) \leq \frac{n+\ell}{d+2}$ if $n > (d+1)\ell$. Moreover, these bounds are best possible."*
- **Note**: By the equality characterization in Theorem 4.2 (`L558–561`), equality $(d + 2)\gamma_d^1(T) = n + \ell$ holds if and only if $T \cong P_d$ ($n = d, \ell = 2$, violating $n \ge d + \ell$) or $T \in \mathcal{T}_d$ ($n = (d + 1)\ell$, falling into Branch 2 rather than Branch 3). Therefore, in exact rational or real arithmetic, strict inequality $\gamma_d(T) \le \gamma_d^1(T) < \frac{n+\ell}{d+2}$ holds for every tree satisfying Branch 3.
- **Formalized proof**: `piecewise_leaf_bounds_branch3_strict` (`Errata.lean`) proves $(d + 2)\gamma_d(T) < n + \ell$, $(d + 2)\gamma_d^1(T) < n + \ell$, and $(\gamma_d^1(T) : \mathbb{Q}) < (n + \ell : \mathbb{Q}) / (d + 2)$ for all $d \ge 2$ and all finite trees satisfying $n \ge d + \ell$ and $(d + 1)\ell < n$.
- **Sharp interpretation**: Sharpness of Branch 3 holds under natural-number floor division $\gamma_d(T) = \gamma_d^1(T) = \lfloor \frac{n + \ell}{d + 2} \rfloor$, witnessed for every $d \ge 2$ by $P_{2d+3}$ in `piecewise_leaf_bounds_sharp` (`LeafBoundsPlus.lean`) and `piecewise_leaf_bounds_branch3_witness_rational` (`Errata.lean`).

## Source & Attribution

- **Title**: *Revisiting d-distance (independent) domination in trees and in bipartite graphs*
- **Author(s)**: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, Gang Zhang
- **Copyright**: Copyright © 2026 Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, Gang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12804v1 (`arXiv:2508.12804v1`); DOI: https://doi.org/10.1016/j.disc.2025.114972; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, constructions, claims, lemmas, propositions, theorems,
corollaries, and key mathematical remarks up to `\end{document}` (`L813`) in
`d-distance-bipartite.tex`
are formalized in `Papers/arxiv_2508_12804/` inside `namespace Papers.arxiv_2508_12804` and
exported via [`Papers/arxiv_2508_12804.lean`](Papers/arxiv_2508_12804/) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized
theorems.

- **Unconditional vs. conditional results**: Every theorem, proposition, claim, lemma, and
  corollary of the paper (including the cited external Ma–Chen 2004 Theorem 3.2,
  whose proof is mechanized from scratch) is proved unconditionally under standard Lean axioms.
  The open Section 5 conjecture (Conjecture 5.1) is formalized as a conditional implication in
  `extremal_trees_indepDistDom_of_bipartite_conjecture`, alongside `completeBipartiteGraph_self_indepDistDomNum`
  witnessing necessity of $d \ge 2$.
- **Formalization notes**: Three source mathematical discrepancies (omitted connectedness in
  Corollary 2.2, the Case 1 intermediate leaf-count sign typo in
  Theorem 4.2, and strict inequality in exact rational/real arithmetic
  for Branch 3 of Corollary 4.5) have compiling counterexamples and adjusted formulations
  documented in [Formalization Notes](#formalization-notes) and formalized in [`Papers/arxiv_2508_12804/Errata.lean`](Papers/arxiv_2508_12804/Errata.lean).
- **Canonical carriers**: Built directly on `Mathlib` (`SimpleGraph`, `IsTree`, `IsBipartite`,
  `pathGraph`, `cycleGraph`, `completeBipartiteGraph`, `corona`, `Sum`), `TauCeti`
  (`pathGraphRevIso`, `cycleGraph_adj_add_one`), and `PaperLib` (`IsDistDominatingSet`,
  `distDomNum`, `IsIndepDistDominatingSet`, `indepDistDomNum`, `IsLeaf`, `leafSet`,
  `IsSupportVertex`, `uniformSubdividedStar`, `IsTree.sector`, `IsTree.bridgeReachSet`).

## Module Map

- [`Papers/arxiv_2508_12804.lean`](Papers/arxiv_2508_12804/): Top-level export module.
- [`Papers/arxiv_2508_12804/Defs.lean`](Papers/arxiv_2508_12804/Defs.lean): Graph constructions (`cliquePathGraph`, `pathCorona`,
  `subdividedDoubleStar`), extremal families (`IsBipartitePathCorona`, `IsPathCoronaTree`,
  `IsMaChenFin`/`IsMaChenTree`, `IsExtremalLeafTree`, `IsExtremalDomLeafTree`), pendant-path
  predicates (`IsAttachedPath`, `IsPathSupportVertex`, `IsDoublePathSupportVertex`), and witnesses.
- [`Papers/arxiv_2508_12804/BipartitePartition.lean`](Papers/arxiv_2508_12804/BipartitePartition.lean): Theorem 2.1,
  connected form of Corollary 2.2, Beineke–Henning
  conjecture (Conjecture 1.1), and $G_{n, k, d}$ counterexample (`L174`).
- [`Papers/arxiv_2508_12804/PathCorona.lean`](Papers/arxiv_2508_12804/PathCorona.lean): Proposition 3.1,
  exact values on $\mathcal{T}_d$, $K_2$, double stars, and `maChenStep`.
- [`Papers/arxiv_2508_12804/MaChenSplit.lean`](Papers/arxiv_2508_12804/MaChenSplit.lean) & [`Papers/arxiv_2508_12804/MaChenTrees.lean`](Papers/arxiv_2508_12804/MaChenTrees.lean): Decomposition
  and full proof of Theorem 3.2 (Ma–Chen 2004, Corollary 1).
- [`Papers/arxiv_2508_12804/AttachedPaths.lean`](Papers/arxiv_2508_12804/AttachedPaths.lean) & [`Papers/arxiv_2508_12804/StructuralTrees.lean`](Papers/arxiv_2508_12804/StructuralTrees.lean):
  Bridge-branch / rooted-sector API and Lemma 3.3 (i)–(v).
- [`Papers/arxiv_2508_12804/ExtremalTreesClaims.lean`](Papers/arxiv_2508_12804/ExtremalTreesClaims.lean),
  [`Papers/arxiv_2508_12804/ExtremalTreesPdSupport.lean`](Papers/arxiv_2508_12804/ExtremalTreesPdSupport.lean),
  [`Papers/arxiv_2508_12804/DiamReductions.lean`](Papers/arxiv_2508_12804/DiamReductions.lean), [`Papers/arxiv_2508_12804/Case22Reduction.lean`](Papers/arxiv_2508_12804/Case22Reduction.lean), &
  [`Papers/arxiv_2508_12804/ExtremalTrees.lean`](Papers/arxiv_2508_12804/ExtremalTrees.lean): Claims A and B,
  diameter reductions, and Theorem 3.4.
- [`Papers/arxiv_2508_12804/MaChenLeafLowerBound.lean`](Papers/arxiv_2508_12804/MaChenLeafLowerBound.lean), [`Papers/arxiv_2508_12804/PayanXuong.lean`](Papers/arxiv_2508_12804/PayanXuong.lean),
  & [`Papers/arxiv_2508_12804/LeafBoundsMin.lean`](Papers/arxiv_2508_12804/LeafBoundsMin.lean): Section 4 $\gamma_1(T) \le n - \ell$ remark
  (`L512`), Payan–Xuong characterization, Theorem 4.1,
  sharpness (`L553`), and Corollary 4.3.
- [`Papers/arxiv_2508_12804/LeafPlusClaims.lean`](Papers/arxiv_2508_12804/LeafPlusClaims.lean) & [`Papers/arxiv_2508_12804/LeafBoundsPlus.lean`](Papers/arxiv_2508_12804/LeafBoundsPlus.lean):
  Claims C and D, Theorem 4.2, Corollary 4.4,
  and Corollary 4.5.
- [`Papers/arxiv_2508_12804/Conjecture.lean`](Papers/arxiv_2508_12804/Conjecture.lean): Section 3 extremal remarks (`L282`), $K_{r, r}$ witness
  (`L718`), and Section 5 deduction from Conjecture 5.1 (`L713–718`).
- [`Papers/arxiv_2508_12804/Errata.lean`](Papers/arxiv_2508_12804/Errata.lean): Counterexamples and adjusted formulations for the three formalization notes.

## Verification Summary

| Source item (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Conjecture 1.1 (`d-distance-bipartite.tex:119-122`) | `beineke_henning_conjecture`, `indepDistDomNum_le_div_of_isTree` (`BipartitePartition.lean`) | `{V : Type*} [Fintype V] {T : SimpleGraph V} {d : ℕ}` with `1 ≤ d`, `T.IsTree`, `d + 1 ≤ Fintype.card V`; exact 1:1 match (`#check @beineke_henning_conjecture` shows no hidden typeclasses or callbacks). | Proves `(d + 1) * T.indepDistDomNum d ≤ Fintype.card V` and `T.indepDistDomNum d ≤ Fintype.card V / (d + 1)`, faithful to $\gamma_d^1(T) \le n / (d + 1)$ in $\mathbb{N}$. | Canonical `SimpleGraph.IsTree` (`Mathlib`) and `SimpleGraph.indepDistDomNum` (`PaperLib`). | Jointly satisfied on `pathGraph (d + 1)`; no division-by-zero issue since `0 < d + 1`; standard Lean axioms only. | `FAITHFUL` |
| Theorem 2.1 (`d-distance-bipartite.tex:144-147`) | `bipartite_partition_indepDistDom` (`BipartitePartition.lean`) | `{V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}` with `1 ≤ d`, `G.Connected`, `G.IsBipartite`, `d + 1 ≤ Fintype.card V`; exact 1:1 match. | `∃ c : V → Fin (d + 1), ∀ i, G.IsIndepDistDominatingSet d (c ⁻¹' {i})`, giving the exact partition into $d + 1$ independent $d$-distance dominating sets via fiber preimages. | Canonical `SimpleGraph.Connected`, `SimpleGraph.IsBipartite`, `IsIndepDistDominatingSet`. | Non-vacuous on `pathGraph (d + 1)` and `cycleGraph (2 * d + 2)`; handles both `diam ≤ d` and `diam ≥ d + 1` branches; standard Lean axioms. | `FAITHFUL` |
| Corollary 2.2 (`d-distance-bipartite.tex:169-172`) | `indepDistDomNum_le_of_connected_isBipartite`, `indepDistDomNum_le_div_of_connected_isBipartite` (`BipartitePartition.lean`), `disconnected_bipartite_counterexample` (`Errata.lean`) | Source omits `G.Connected`; repaired Lean theorems add `G.Connected` inherited from Theorem 2.1, while `disconnected_bipartite_counterexample` requires only `1 ≤ d`. | Amended bound proves `(d + 1) * G.indepDistDomNum d ≤ Fintype.card V` and division form; counterexample proves `pathGraph d ⊕g pathGraph 2` is bipartite of order `d + 2 ≥ d + 1` with `G.indepDistDomNum d = 2 > (d + 2) / (d + 1)`. | `SimpleGraph.IsBipartite`, `SimpleGraph.Connected`, `SimpleGraph.sum` (`⊕g`), `SimpleGraph.indepDistDomNum`. | Disconnected counterexample satisfies every hypothesis stated in Corollary 2.2; amended form verified on `cycleGraph (2 * d + 2)`. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Sec. 2 Remark $G_{n, k, d}$ (`d-distance-bipartite.tex:174`) | `cliquePathGraph`, `card_cliquePathGraph` (`Defs.lean`), `distDomNum_cliquePathGraph`, `indepDistDomNum_cliquePathGraph`, `cliquePathGraph_exceeds_bipartite_bound` (`BipartitePartition.lean`) | `{n k d : ℕ}` with `1 ≤ d`, `d + 2 ≤ n`, `2 ≤ k` matching $n \ge d + 2, k \ge 2$ (`1 ≤ d, 1 ≤ n, 1 ≤ k` for exact invariants). | Proves $\lvert V(G_{n,k,d}) \rvert = n(dk + 1)$, $\gamma_d(G_{n,k,d}) = n$, $\gamma_d^1(G_{n,k,d}) = 1 + (n - 1)k$, and `Fintype.card _ < (d + 1) * (cliquePathGraph n k d).indepDistDomNum d`. | Genuine `SimpleGraph (Fin n ⊕ Fin n × Fin k × Fin d)` on `pathGraph d` and complete graph adjacency on `Fin n`. | Verified on $n = d + 2, k = 2$; handles $\mathbb{N}$ subtraction `n - 1` safely under `1 ≤ n`. | `FAITHFUL` |
| Sec. 3 Defs (Figs. 1–2, `d-distance-bipartite.tex:182-372,381-387`) | `pathCorona`, `IsBipartitePathCorona`, `IsPathCoronaTree`, `maChenStep`, `IsMaChenFin`, `IsMaChenTree`, `IsAttachedPath`, `IsPathSupportVertex`, `IsDoublePathSupportVertex`, `subdividedDoubleStar` (`Defs.lean`) | Type-polymorphic `pathCorona H d` and families matching $\mathcal{B}_d$, $\mathcal{T}_d$, $\zeta_1$ (Fig. 2), and pendant $P_k$- / $(P_i, P_j)$-support vertices. | Exact isomorphism-invariant characterizations plus `witness_pathGraph_four_in_T1`, `witness_pathGraph_two_not_in_Td`, `witness_pathCorona_two_two_in_B2`, and `isPathSupportVertex_one_iff_isSupportVertex`. | `SimpleGraph`, `pathGraph`, `corona`, `IsSupportVertex` (`PaperLib`), `uniformSubdividedStar` (`PaperLib`), `bridgeReachSet` (`PaperLib`). | Both positive and negative non-vacuous membership witnesses verified; `isTree_pathCorona`, `maChenStep_isTree`, and `isTree_subdividedDoubleStar` proved. | `FAITHFUL` |
| Proposition 3.1 (`d-distance-bipartite.tex:271-274`) | `extremal_bipartite_graphs_value_indepDistDomNum`, `extremal_bipartite_graphs_value_indepDistDomNum_div`, `distDomNum_pathCorona_and_indepDistDomNum` (`PathCorona.lean`) | `{V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}` with `IsBipartitePathCorona G d` (requiring `2 ≤ d` and `G ≃g pathCorona H d` for bipartite `H`). | Proves `(d + 1) * G.indepDistDomNum d = Fintype.card V` and `G.indepDistDomNum d = Fintype.card V / (d + 1)`. | `IsBipartitePathCorona`, `pathCorona`, `indepDistDomNum`. | Exact divisibility $(d + 1) \mid \lvert V(G) \rvert$ avoids $\mathbb{N}$ division truncation; inhabited on `pathCorona (pathGraph 2) 2`. | `FAITHFUL` |
| Sec. 3 Extremal Value Remarks (`d-distance-bipartite.tex:282`) | `indepDistDomNum_eq_one_of_card_le_succ`, `cycleGraph_double_add_two_indepDistDomNum`, `completeBipartiteGraph_self_indepDistDomNum` (`Conjecture.lean`) | Connected finite graph of order `≤ d + 1` (generalizes `= d + 1`), `1 ≤ d` for `cycleGraph (2 * d + 2)`, and `1 ≤ r` for `K_{r,r}`. | Proves $\gamma_d^1(G) = 1$ (for `n ≤ d + 1`), $\gamma_d^1(C_{2d+2}) = 2$, and $\gamma_1^1(K_{r,r}) = r$ (`Conjecture.lean`). | Canonical `cycleGraph`, `completeBipartiteGraph`, `IsBipartite`, `indepDistDomNum`. | Verified on $C_4$ ($d = 1$), $C_6$ ($d = 2$), and $K_{3,3}$; first statement strictly `GENERALIZES` `n = d + 1` to `n ≤ d + 1`. | `GENERALIZES` |
| Theorem 3.2 (`d-distance-bipartite.tex:376-379`, Ma–Chen 2004 Cor. 1) | `extremal_trees_indepDom_one` (`MaChenTrees.lean`) | `{V : Type*} [Fintype V] {T : SimpleGraph V}` with `T.IsTree`; exact 1:1 match. | `2 * T.indepDistDomNum 1 = Fintype.card V ↔ IsMaChenTree T` proved unconditionally from first principles. | `SimpleGraph.IsTree`, `IsMaChenTree`, `maChenStep`, `indepDistDomNum`. | Verified on `pathGraph 2`, `doubleStar m m`, and `witness_pathGraph_four_in_T1`; standard Lean axioms only. | `FAITHFUL` |
| Lemma 3.3 (`d-distance-bipartite.tex:391-402`) | `structural_tree_lemma` (`StructuralTrees.lean`) | `{V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]`, `T.IsTree`, `2 ≤ d`, `T.diam = s`, `2 * d + 1 ≤ s`, diametrical `p : T.Walk x y`, `¬ IsPathSupportVertex T (d + 1) w`, `¬ IsDoublePathSupportVertex T a b z` (`1 ≤ a ≤ d - 1`, `1 ≤ b ≤ d`). | Proves all 5 clauses (i)–(v) on 0-indexed `p.getVert` (`k ∈ [1, d-1] ∪ [s-d+1, s-1]`, `k ∈ {d, s - d}`), `uniformSubdividedStar t d` sectors (`t ≥ 2`), and `subdividedDoubleStar t₁ t₂ d` for `s = 2d + 1`. | Canonical `T.diam`, `Walk.getVert`, `hT.sector`, `uniformSubdividedStar`, `subdividedDoubleStar`. | 0-based `p.getVert k` aligns 1:1 with 1-based $v_{k+1}$ in TeX; witnessed on `case1WitnessTree` ($d = 2, s = 7$). | `FAITHFUL` |
| Claim A (`d-distance-bipartite.tex:423-426`) | `not_isDoublePathSupportVertex_of_extremal` (`ExtremalTreesClaims.lean`) | `T.IsTree`, `2 ≤ d`, `2 * (d + 1) ≤ Fintype.card V`, `(d + 1) * T.indepDistDomNum d = Fintype.card V`, `1 ≤ i ≤ d - 1`, `1 ≤ j ≤ d`. | `¬ IsDoublePathSupportVertex T i j v`. | `IsDoublePathSupportVertex`, `indepDistDomNum`. | Exact hypotheses from enclosing Section 3 induction step (`n ≥ 2(d + 1)` and extremality); satisfied on `pathCorona (pathGraph 2) 2`. | `FAITHFUL` |
| Claim B (`d-distance-bipartite.tex:437-440`) | `isPathCoronaTree_of_isPathSupportVertex_succ` (`ExtremalTrees.lean`) | Universe-polymorphic `{V : Type u} [Fintype V]`, `T.IsTree`, `2 ≤ d`, `2 * (d + 1) ≤ Fintype.card V`, `(d + 1) * T.indepDistDomNum d = Fintype.card V`, `IsPathSupportVertex T (d + 1) v`. | `IsPathCoronaTree T d` ($T \in \mathcal{T}_d$). | `IsPathSupportVertex`, `IsPathCoronaTree`. | Handles both `n' = d + 1` ($P_{2d+2}$) and `T' ∈ 𝒯_d` induction cases cleanly across universe `u`. | `FAITHFUL` |
| Theorem 3.4 (`d-distance-bipartite.tex:415-418`) | `extremal_trees_indepDistDom` (`ExtremalTrees.lean`) | `{V : Type u} [Fintype V] {T : SimpleGraph V}`, `T.IsTree`, `2 ≤ d`; exact 1:1 match. | `(d + 1) * T.indepDistDomNum d = Fintype.card V ↔ Fintype.card V = d + 1 ∨ IsPathCoronaTree T d`. | `SimpleGraph.IsTree`, `indepDistDomNum`, `IsPathCoronaTree`. | Verified on $P_3$ ($n = d + 1 = 3$ at $d = 2$) and `pathCorona (pathGraph 2) 2`; works for small `n < d + 1` trivially. | `FAITHFUL` |
| Sec. 4 $\gamma_1(T) \le n - \ell$ & $\gamma_1^1$ Counterexample (`d-distance-bipartite.tex:512`) | `distDomNum_one_le_card_sub_leafSet`, `distDomNum_one_eq_card_sub_leafSet_iff`, `corona_pathCorona_one_indepDistDomNum` (`LeafBoundsMin.lean`) | `T.IsTree` with `3 ≤ Fintype.card V` (tacit non-trivial order bound ruling out $K_1, K_2$ where non-leaves are empty); `H.IsTree` and `2 ≤ r` for $T' \circ \overline{K_r}$. | Proves $\gamma_1(T) \le n - \ell$ (`= n - ℓ` iff every vertex is a leaf or support vertex) and $n - \ell < \gamma_1^1((H \circ P_1) \circ \overline{K_r})$ when `1 ≤ \lvert V(H) \rvert`. | `SimpleGraph.distDomNum`, `SimpleGraph.leafSet`, `SimpleGraph.IsLeaf`, `SimpleGraph.IsSupportVertex`, `SimpleGraph.corona`. | Explicit `3 ≤ Fintype.card V` guards `V \ L(T) ≠ ∅`; `corona_pathCorona_one_indepDistDomNum` witnessed for `H = pathGraph 2`, `r = 2`. | `FAITHFUL` |
| Theorem 4.1 & Sharpness (`d-distance-bipartite.tex:525-528,553`) | `mul_indepDistDomNum_le_card_sub_leafSet`, `indepDistDomNum_le_card_sub_leafSet_div`, `mul_indepDistDomNum_eq_card_sub_leafSet_iff`, `exists_tree_card_sub_leafSet_lt_and_indepDistDomNum_gt` (`LeafBoundsMin.lean`) | `{V : Type u} [Fintype V]`, `T.IsTree`, `2 ≤ d`, `d ≤ Fintype.card V - T.leafSet.ncard`; `2 ≤ d`, `1 ≤ m < d` for `L553` sharpness. | `d * T.indepDistDomNum d ≤ Fintype.card V - T.leafSet.ncard` (plus division form), equality iff `IsExtremalLeafTree T d`, and counterexample $P_{m+2}$ when $n - \ell = m < d$. | `IsExtremalLeafTree` ($\mathcal{F}_d$), `IsMaChenTree` ($d = 2$), `IsPathCoronaTree` ($d \ge 3$), `leafSet`. | Uses `two_mul_distDomNum_one_eq_iff` (`PayanXuong.lean`) and `maChenTree_compl_leafSet_lower_bound` (`MaChenLeafLowerBound.lean`) with $\mathbb{N}$ subtraction guarded by `d ≤ n - ℓ`. | `FAITHFUL` |
| Claim C (`d-distance-bipartite.tex:566-570`) | `indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex` (`LeafBoundsPlus.lean`) | `T.IsTree`, `2 ≤ d`, `1 ≤ i ≤ d - 1`, `1 ≤ j ≤ d`, `i ≤ j`, `2 * d + 2 ≤ Fintype.card V`, `IsDoublePathSupportVertex T i j v`. | `(d + 2) * T.indepDistDomNum d < Fintype.card V + T.leafSet.ncard`. | `IsDoublePathSupportVertex`, `indepDistDomNum`, `leafSet`. | Matches enclosing `n ≥ 2d + 2` regime in Section 4 induction. | `FAITHFUL` |
| Claim D (`d-distance-bipartite.tex:583-586`) | `indepDistDomNum_le_add_leafSet_of_isPathSupportVertex_succ` (`LeafBoundsPlus.lean`) | `{V : Type u} [Fintype V]`, `T.IsTree`, `2 ≤ d`, `2 * d + 2 ≤ Fintype.card V`, `IsPathSupportVertex T (d + 1) v`. | Upper bound `(d + 2) * T.indepDistDomNum d ≤ n + ℓ` and equality forces `IsPathCoronaTree T d`. | `IsPathSupportVertex`, `IsPathCoronaTree`, `indepDistDomNum`, `leafSet`. | Covers Case D1 ($\deg(v) \ge 3$) and Case D2 ($\deg(v) = 2$) faithfully. | `FAITHFUL` |
| Theorem 4.2 (`d-distance-bipartite.tex:558-561`) | `mul_indepDistDomNum_le_card_add_leafSet`, `indepDistDomNum_le_card_add_leafSet_div`, `mul_indepDistDomNum_eq_card_add_leafSet_iff` (`LeafBoundsPlus.lean`) | `{V : Type u} [Fintype V]`, `T.IsTree`, `2 ≤ d`, `d ≤ Fintype.card V`; exact 1:1 match. | `(d + 2) * T.indepDistDomNum d ≤ Fintype.card V + T.leafSet.ncard` (plus division form), equality iff `Nonempty (T ≃g pathGraph d) ∨ IsPathCoronaTree T d`. | `pathGraph`, `IsPathCoronaTree`, `indepDistDomNum`, `leafSet`. | Witnessed on `pathGraph d` and `pathCorona (pathGraph 2) d`; proof uses corrected Case 1 leaf bound below. | `FAITHFUL` |
| Theorem 4.2 Case 1 proof step (`d-distance-bipartite.tex:631-638`) | `case1_diam_reduction` (`DiamReductions.lean`), `case1WitnessTree`, `case1_leaf_typo_counterexample` (`Errata.lean`) | Standing hypotheses of Case 1 along diametrical path (`2d + 2 ≤ diam`, no $P_{d+1}$-support, no $(P_i, P_j)$-support, children of $v_{d+2}$ have degree `≥ 3`). | Source prints `ℓ' ≤ ℓ - 2p - 1` (contradicted by `case1WitnessTree` at $d = 2$ where $\ell = 4, p = 2, \ell' = 3 > -1$); repaired `case1_diam_reduction` proves `ℓ' + 2(p - 1) ≤ ℓ + 1` (`ℓ' ≤ ℓ - 2p + 3`), sharp on `case1WitnessTree`. | `case1WitnessTree`, `IsPathSupportVertex`, `IsDoublePathSupportVertex`, `bridgeReachSet`. | Jointly verified on concrete `12`-vertex `Fin 12` tree `case1WitnessTree` satisfying all Case 1 hypotheses. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Corollary 4.3 (`d-distance-bipartite.tex:683-686`) | `mul_distDomNum_le_card_sub_leafSet`, `distDomNum_le_card_sub_leafSet_div`, `mul_distDomNum_eq_card_sub_leafSet_iff` (`LeafBoundsMin.lean`) | `{V : Type u} [Fintype V]`, `T.IsTree`, `2 ≤ d`, `d ≤ Fintype.card V - T.leafSet.ncard`; exact 1:1 match. | `d * T.distDomNum d ≤ Fintype.card V - T.leafSet.ncard` (plus division form), equality iff `IsExtremalDomLeafTree T d` ($\mathcal{F}_d'$). | `distDomNum`, `IsExtremalDomLeafTree`, `two_mul_distDomNum_one_eq_iff` (`PayanXuong.lean`). | Handles both $d = 2$ ($\mathcal{F}_2' = \{T - L(T) \in \{K_2\} \cup \mathcal{T}_1\}$) and $d \ge 3$ ($\mathcal{F}_d' = \mathcal{F}_d$). | `FAITHFUL` |
| Corollary 4.4 (`d-distance-bipartite.tex:688-691`) | `mul_distDomNum_le_card_add_leafSet`, `distDomNum_le_card_add_leafSet_div`, `mul_distDomNum_eq_card_add_leafSet_iff` (`LeafBoundsPlus.lean`) | `{V : Type u} [Fintype V]`, `T.IsTree`, `2 ≤ d`, `d ≤ Fintype.card V`; exact 1:1 match. | `(d + 2) * T.distDomNum d ≤ Fintype.card V + T.leafSet.ncard` (plus division form), equality iff `Nonempty (T ≃g pathGraph d) ∨ IsPathCoronaTree T d`. | `distDomNum`, `pathGraph`, `IsPathCoronaTree`. | Witnessed on $P_d$ ($n = d$) and $P_2 \circ P_d$. | `FAITHFUL` |
| Corollary 4.5 (`d-distance-bipartite.tex:695-707`) | `piecewise_leaf_bounds`, `piecewise_leaf_bounds_sharp` (`LeafBoundsPlus.lean`), `piecewise_leaf_bounds_branch3_strict`, `piecewise_leaf_bounds_branch3_witness_rational` (`Errata.lean`) | `{V : Type*} [Fintype V] {T : SimpleGraph V}`, `T.IsTree`, `2 ≤ d`, `d + T.leafSet.ncard ≤ Fintype.card V`; exact 1:1 match. | Proves $\gamma_d \le \gamma_d^1$, all three piecewise $\mathbb{N}$-division bounds (`piecewise_leaf_bounds`), floor sharpness in $\mathbb{N}$ on $P_{d+2}$, $P_2 \circ P_d$, $P_{2d+3}$ (`piecewise_leaf_bounds_sharp`), and strict inequality in $\mathbb{Q}$ on Branch 3 (`piecewise_leaf_bounds_branch3_strict`). | `distDomNum`, `indepDistDomNum`, `leafSet`, `pathGraph`, `pathCorona`. | Exposes exact-rational strictness vs. floor-division sharpness for Branch 3; all three branches inhabited for every $d \ge 2$. | `SOURCE_ERRATA_REPAIRED` (with counterexample in [Formalization Notes](#formalization-notes)) |
| Conjecture 5.1 & $d \ge 2$ Necessity (`d-distance-bipartite.tex:713-718`) | `extremal_trees_indepDistDom_of_bipartite_conjecture`, `completeBipartiteGraph_self_indepDistDomNum` (`Conjecture.lean`) | Universe-polymorphic `T.IsTree`, `2 ≤ d`, explicit bipartite conjecture hypothesis `hconj` matching Conjecture 5.1 1:1; `1 ≤ r` for $K_{r, r}$. | Deduces `(d + 1) * T.indepDistDomNum d = Fintype.card V ↔ Fintype.card V = d + 1 ∨ IsPathCoronaTree T d` from `hconj`; proves $\gamma_1^1(K_{r,r}) = r$ and $K_{r,r} \notin \{C_4\} \cup \mathcal{B}_1 \cup \{\lvert V \rvert = 2\}$ for $r \ge 3$. | `IsBipartite`, `cycleGraph`, `IsBipartitePathCorona`, `IsPathCoronaTree`, `completeBipartiteGraph`. | Conjecture 5.1 passed strictly as an explicit `Prop` hypothesis (`hconj`) rather than an axiom; verified on $K_{3,3}$. | `FAITHFUL` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_12804
lake exe axioms --module Papers.arxiv_2508_12804
```
