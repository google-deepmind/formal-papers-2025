# Formalization of `arXiv:2510.26426`: Note on Long Directed Cycles in Eulerian Digraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Note on Long Directed Cycles in Eulerian Digraphs*
- **Authors**: Jiangdong Ai, Gregory Gutin, Fankang He, Anders Yeo
- **Source**: `arXiv:2510.26426v1` (2025-10-30 e-print in `main.tex`)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero `sorry`s.

## Formalization Notes

**Paper**: Jiangdong Ai, Gregory Gutin, Fankang He, Anders Yeo, *Note on Long Directed Cycles in Eulerian Digraphs*, `arXiv:2510.26426` (2025-10-30, `main.tex`).

Two minor clerical statement discrepancies and one implicit cardinality domain condition in the compiled preprint (`arXiv:2510.26426`) are noted below, each paired with a compiling counterexample on genuine carriers and its adjusted formulation in the formalization. None affects the mathematical validity of Theorem 1.4 (`main.tex:228–230`) on nontrivial Eulerian digraphs (`n ≥ 2`) or Theorem 3.1 (`main.tex:301–303`).

### 1. Conjecture 1.1 — unweighted *length* vs. total arc weight (`main.tex:200–202`)

- **Source location**: `main.tex:200–202` (Section 1, Conjecture 1.1, citing Bollobás and Scott, 1996).
- **Note**: The compiled text asks for *"a directed cycle of length at least $c \cdot w(G)/n$ for some universal constant $c > 0$"*, writing unweighted cycle **length** instead of total cycle **arc weight** $w(C)$. Since scaling nonnegative arc weights $w$ by an arbitrary positive factor increases $w(G)$ linearly while every simple directed cycle in an $n$-vertex digraph has at most $n$ arcs, the literal unweighted-length statement fails for every $c > 0$.
- **Compiling counterexample**: Inside `Papers.arxiv_2510_26426` (`Papers/arxiv_2510_26426/MainTheorem.lean`), `Papers.arxiv_2510_26426.loopless_top_fin_two_literal_length_counterexample` and `Papers.arxiv_2510_26426.bollobasScott_literal_length_counterexample` instantiate `D = (⊤ : Digraph (Fin 2)).loopless` (finite, loopless, strongly connected, balanced) with `w _ _ := 3 / c` for any `c > 0`, giving `c * w(D) / 2 = 3` while every directed cycle `C` in `D` satisfies `C.length ≤ 2`.
- **Formalization**: Replace `C.length` with total directed cycle arc weight `PaperLib.Digraph.directedCycleArcWeight C w`, formalized in `PaperLib.Digraph.BollobasScottWeightedCycleConjecture` (`PaperLib/Combinatorics/Digraph/EulerianCycle.lean`), which implies `PaperLib.Digraph.EulerianLongCycleConjecture` under unit weights `w ≡ 1` (`PaperLib.Digraph.bollobasScottWeightedCycleConjecture_imp_eulerianLongCycleConjecture`).

### 2. Section 2 back-arc endpoint order and Lemma 2.1 (`main.tex:250–253`)

- **Source location**: `main.tex:250–253` (Section 2, definition of *back arc* at line 250 and Lemma 2.1 at lines 251–253).
- **Note**: Line 250 recalls an arc $uv$ as a back arc if $u$ lies at an upper level than $v$ and *"there is a directed path in $F$ from $u$ to $v$"*, reversing the ancestor-to-vertex direction stated in Section 1 (`main.tex:225`: *"arcs directed from vertices to their ancestors"*). In any out-branching $F$ rooted at $r$, a directed path in $F$ from $u$ to $v$ forces $\ell_F(r, u) \le \ell_F(r, v)$, contradicting that $u$ lies at a strictly upper level than $v$. Consequently, the literal condition of line 250 is unsatisfiable in any out-branching, and the literal statement of Lemma 2.1 fails whenever a final out-branching has an upper-to-lower arc.
- **Compiling counterexample**: Inside `Papers.arxiv_2510_26426` (`Papers/arxiv_2510_26426/FinalOutBranching.lean`), `Papers.arxiv_2510_26426.literal_backArc_impossible` proves that `F.outBranchingLevel r v < F.outBranchingLevel r u ∧ Relation.ReflTransGen F.Adj u v` cannot hold in any `D.IsOutBranchingAt F r`, and `Papers.arxiv_2510_26426.literal_lemma_back_arc_counterexample` shows that on `Digraph.cycleFinThree` with final out-branching `Digraph.orientedPath 3` rooted at `0`, the upper-to-lower arc `(2, 0)` admits no directed path in `orientedPath 3` from `2` to `0` while satisfying `Digraph.IsBackArc`.
- **Formalization**: Define back arcs via a positive-length directed path in $F$ from $v$ to $u$ (`Digraph.IsBackArc F u v := Relation.TransGen F.Adj v u` in `PaperLib/Combinatorics/Digraph/OutBranching.lean`), matching `main.tex:225` and yielding `Papers.arxiv_2510_26426.lemma_back_arc`.

### 3. Theorem 1.4 — implicit nontriviality condition `n ≥ 2` (`main.tex:228–230, 272`)

- **Source location**: `main.tex:228–230` (Section 1, Theorem 1.4) and `main.tex:272` (*"Suppose the longest directed cycle in $D$ is of length $t$"*).
- **Note**: Theorem 1.4 states the cycle lower bound for an $n$-vertex Eulerian digraph without explicitly writing $n \ge 2$. However, a loopless digraph on $n \le 1$ vertices has $0$ arcs ($d = 0$, $\sqrt{2d} - 3/2 = -3/2$) and contains no directed cycle (every directed cycle in a loopless digraph has length at least $2$), so the longest-cycle assumption at `main.tex:272` implicitly requires $n \ge 2$.
- **Compiling counterexample**: Inside `Papers.arxiv_2510_26426` (`Papers/arxiv_2510_26426/MainTheorem.lean`), `Papers.arxiv_2510_26426.subsingleton_loopless_no_directedCycle` proves that every loopless digraph on a subsingleton vertex type (`Fintype.card V ≤ 1`) is Eulerian with `avgOutDegree D = 0` and admits no directed cycle, and `Papers.arxiv_2510_26426.bot_fin_one_literal_main_counterexample` exhibits `(⊥ : Digraph (Fin 1))` (`n = 1`, `d = 0`) as a concrete counterexample to the unguarded statement.
- **Formalization**: `Papers.arxiv_2510_26426.exists_longest_isDirectedCycle`, `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge_of_isEulerian`, `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge`, and `Papers.arxiv_2510_26426.exists_isCycle_length_ge` make the implicit `[Nontrivial V]` (`n ≥ 2`) hypothesis explicit.

## Source & Attribution

- **Title**: *Note on Long Directed Cycles in Eulerian Digraphs*
- **Author(s)**: Jiangdong Ai, Gregory Gutin, Fankang He, Anders Yeo
- **Copyright**: Copyright © 2025 Jiangdong Ai, Gregory Gutin, Fankang He, Anders Yeo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26426 (`arXiv:2510.26426`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, lemmas, Claim 1 (Claim 2.3), Theorem 1.4, and Theorem 3.1 from `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Digraphs without loops or multiple arcs are modeled directly on Mathlib's `Digraph V` with `Digraph.IsLoopless`, and Eulerian digraphs on finite vertex types are modeled by `PaperLib.Digraph.IsEulerian` (`Digraph.IsStronglyConnected ∧ Digraph.IsBalanced`).
- In the cycle lower bound (`Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge_of_isEulerian` / `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge`), nontriviality `[Nontrivial V]` (`n ≥ 2`) is made explicit, since a loopless digraph on `n ≤ 1` vertices has zero arcs (`d = 0`) and no directed cycle.
- In Section 3's directed-path lower bound (`Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_of_isEulerian` / `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_from`), only `[Fintype V]` together with a prescribed starting vertex `v : V` (`n ≥ 1`) is needed, matching the zero-arc singleton path at `n = 1`.
- The three motivating open conjectures from Section 1 (`PaperLib.Digraph.BollobasScottWeightedCycleConjecture`, `PaperLib.Digraph.EulerianLongCycleConjecture`, `PaperLib.Digraph.EulerianLongPathConjecture`) and their conditional reductions are formalized as `Prop` predicates in `PaperLib.Combinatorics.Digraph.EulerianCycle`.
- Two minor clerical statement discrepancies (Conjecture 1.1 writing cycle *length* instead of total arc weight at `main.tex:200–202`, and the Section 2 recall of *back arc* reversing `u` and `v` at `main.tex:250–253`) and the implicit `n ≥ 2` condition on Theorem 1.4 (`main.tex:228–230`) are documented and paired with compiling counterexamples (`Papers.arxiv_2510_26426.bollobasScott_literal_length_counterexample`, `Papers.arxiv_2510_26426.literal_backArc_impossible`, `Papers.arxiv_2510_26426.literal_lemma_back_arc_counterexample`, `Papers.arxiv_2510_26426.subsingleton_loopless_no_directedCycle`, `Papers.arxiv_2510_26426.bot_fin_one_literal_main_counterexample`); see `## Formalization Notes`.

## Module Overview

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1: Eulerian digraphs, average out-degree, and open conjectures (Conjectures 1.1–1.3) | `PaperLib.Combinatorics.Digraph.EulerianCycle` | `PaperLib.Digraph.IsEulerian`, `PaperLib.Digraph.avgOutDegree`, `PaperLib.Digraph.BollobasScottWeightedCycleConjecture`, `PaperLib.Digraph.EulerianLongCycleConjecture`, `PaperLib.Digraph.EulerianLongPathConjecture`, `PaperLib.Digraph.bollobasScottWeightedCycleConjecture_imp_eulerianLongCycleConjecture`, `PaperLib.Digraph.eulerianLongCycleConjecture_imp_eulerianLongPathConjecture` |
| Sec. 2: Out-branchings, levels, back arcs, elementary swaps, and final out-branchings | `PaperLib.Combinatorics.Digraph.OutBranching` | `Digraph.IsOutBranchingAt`, `Digraph.outBranchingLevel`, `Digraph.IsBackArc`, `Digraph.CanElementarySwap`, `Digraph.elementarySwap`, `Digraph.IsFinalOutBranchingAt`, `Digraph.IsStronglyConnected.exists_isFinalOutBranchingAt`, `Digraph.IsOutBranchingAt.isDirectedCycle_of_isBackArc` |
| Sec. 2: Lemma 2.1, Lemma 2.2, level cuts, and triangular engine | `Papers.arxiv_2510_26426.FinalOutBranching` | `Papers.arxiv_2510_26426.levelSet`, `Papers.arxiv_2510_26426.levelSetFinset`, `Papers.arxiv_2510_26426.levelPrefixFinset`, `Papers.arxiv_2510_26426.forwardArcCount`, `Papers.arxiv_2510_26426.backArcCount`, `Papers.arxiv_2510_26426.arcCount_eq_forwardArcCount_add_backArcCount`, `Papers.arxiv_2510_26426.lemma_back_arc`, `Papers.arxiv_2510_26426.lemma_euler_cut`, `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_cut_bound`, `Papers.arxiv_2510_26426.real_sqrt_two_mul_sub_three_halves_le`, `Papers.arxiv_2510_26426.literal_backArc_impossible`, `Papers.arxiv_2510_26426.literal_lemma_back_arc_counterexample` |
| Sec. 1 & 2: Back-arc bound, Claim 1 (Claim 2.3), and Theorem 1.4 | `Papers.arxiv_2510_26426.MainTheorem` | `Papers.arxiv_2510_26426.backArcCount_le_card_mul_sub_one`, `Papers.arxiv_2510_26426.claim1_inCutArcCount_levelPrefix_le`, `Papers.arxiv_2510_26426.claim1_forwardArcCount_le`, `Papers.arxiv_2510_26426.exists_longest_isDirectedCycle`, `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge_of_isEulerian`, `Papers.arxiv_2510_26426.exists_isDirectedCycle_length_ge`, `Papers.arxiv_2510_26426.exists_isCycle_length_ge`, `Papers.arxiv_2510_26426.loopless_top_fin_four_main_witness`, `Papers.arxiv_2510_26426.loopless_top_fin_two_literal_length_counterexample`, `Papers.arxiv_2510_26426.bollobasScott_literal_length_counterexample`, `Papers.arxiv_2510_26426.subsingleton_loopless_no_directedCycle`, `Papers.arxiv_2510_26426.bot_fin_one_literal_main_counterexample` |
| Sec. 3: Concluding directed-path bound from any vertex `v` (Theorem 3.1) | `Papers.arxiv_2510_26426.DirectedPathBound` | `Papers.arxiv_2510_26426.exists_longest_isDirectedPath_from`, `Papers.arxiv_2510_26426.outBranchingLevel_le_of_maxPathLength`, `Papers.arxiv_2510_26426.backArcCount_le_card_mul_of_level_le`, `Papers.arxiv_2510_26426.inCutArcCount_levelPrefix_le_of_level_le`, `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_level_le`, `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_of_isEulerian`, `Papers.arxiv_2510_26426.exists_isDirectedPath_length_ge_from`, `Papers.arxiv_2510_26426.exists_arrowWalk_isPath_length_ge_from`, `Papers.arxiv_2510_26426.bot_fin_one_path_witness` |
