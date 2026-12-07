# Optimal Stability Results on Color-Biased Hamilton Cycles (`arXiv:2507.17739v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wenchong Chen, Mingyuan Rong, and Zixiang Xu,
*Optimal stability results on color-biased Hamilton cycles* (`arXiv:2507.17739v2`).

## Formalization Notes

All references below are to the compiled source `arxiv_V2.tex` (strictly before `\end{document}`, excluding commented draft blocks) of `arXiv:2507.17739v2` (*Optimal stability results on color-biased Hamilton cycles*, Wenchong Chen, Mingyuan Rong, Zixiang Xu). Each discrepancy is accompanied by a compiling Lean counterexample on genuine `SimpleGraph (Fin n)` carriers in [Counterexamples.lean](Papers/arxiv_2507_17739/Counterexamples.lean) (or [MainResults.lean](Papers/arxiv_2507_17739/MainResults.lean)) and a repaired formalization.

---

### 1. Missing distinctness condition `k ≠ ℓ` in Proposition 2.4 (line 455)

- **Source location**: `arxiv_V2.tex` (`arXiv:2507.17739v2`), Section 2.3, Proposition 2.4 (lines 451–458).
- **Note**: Proposition 2.4 asserts that for every vertex $v \in V(G')$, *exactly one* of (1) $v \in A(j,k,\ell)$ for distinct $j,k,\ell \in [r]$, (2) $v \in B(k,\ell)$ for some $k,\ell \in [r]$, or (3) $v \in C(k)$ for some $k \in [r]$ holds. However, item (2) omits the distinctness condition $k \neq \ell$, whereas the proof (lines 463–468) restricts edge type $b(k,\ell)$ to distinct $k \neq \ell$ and assigns monochromatic $k$-triangles to edge type $c(k)$. Because $B(k,k) \subseteq C(k)$ holds identically (`typeB_self_subset_typeC` in [LocalStructure.lean](Papers/arxiv_2507_17739/LocalStructure.lean)), every vertex whose incident and neighborhood edges all receive color $k$ satisfies both $v \in B(k,k)$ and $v \in C(k)$, falsifying mutual exclusivity.
- **Lean counterexample**: `errata_prop_local_not_unique` in [Counterexamples.lean](Papers/arxiv_2507_17739/Counterexamples.lean) constructs `prunedGeneralGraph q m` on $n = 400 q m$ vertices ($q, m \ge 1$) with exact minimum degree $n/2 + 24m$ ($r = 2$), zero cycle color-bias, and shows that for every induced subgraph $G[U]$ deleting at most $20m$ vertices, $G[U]$ has no bad bowties yet contains a vertex in both `typeB χ' 1 1` and `typeC χ' 1`.
- **Amended formalization**: `local_classification` in [LocalStructure.lean](Papers/arxiv_2507_17739/LocalStructure.lean) restores $k \neq \ell$ in branch (2), yielding a genuinely mutually exclusive three-way partition.

---

### 2. Transposed color indices in `B(k, ℓ)` in Proposition 2.5 (lines 487 and 496)

- **Source location**: `arxiv_V2.tex` (`arXiv:2507.17739v2`), Section 2.3, Proposition 2.5 (lines 487 and 496; proof line 510; and Section 2.4 lines 587–640).
- **Note**: Proposition 2.5 states the dominant-color decomposition as
  $$V(G') = \left(\bigcup_{\ell \in [r] \setminus \{k\}} B(k, \ell)\right) \cup C(k),$$
  and Section 2.4 subsequently uses $B(k, \ell)$ for the vertices whose incident edges are colored $\ell$. By the definition of Type B on lines 435–438, however, $v \in B(a, b)$ requires $L(v) = \{a\}$ (all incident edges of $v$ have color $a$) and every edge inside $G'[N^a(v)]$ to have color $b$. Accordingly, a neighbor $u \notin C(k)$ of a vertex $v \in C(k)$ along an $\ell$-colored edge ($\ell \neq k$) has $L(u) = \{\ell\}$ and neighborhood inside $C(k)$ monochromatic in color $k$, so $u \in B(\ell, k)$ rather than $B(k, \ell)$. (Equivalently, in the general extremal construction on lines 187–192, $V_r = C(r)$ and $V_\ell = B(\ell, r)$ for $\ell \neq r$.)
- **Lean counterexample**: `errata_prop_main_structure_swapped_typeB` in [Counterexamples.lean](Papers/arxiv_2507_17739/Counterexamples.lean) shows on `prunedGeneralGraph q m` ($r = 2$, $n = 400 q m$, $\delta(G) = n/2 + 24m$, zero cycle color-bias) that for every $U$ deleting at most $20m$ vertices, no $k \in \mathrm{Fin}\ 2$ satisfies $U = (\bigcup_{\ell \neq k} B(k, \ell)) \cup C(k)$.
- **Amended formalization**: `main_structure_ne_three`, `main_structure_three`, `main_structure_dichotomy`, `BCPart`, and `hasDominantColorStability_of_typeBC_cover` ([LocalStructure.lean](Papers/arxiv_2507_17739/LocalStructure.lean), [MainResults.lean](Papers/arxiv_2507_17739/MainResults.lean)) use `typeB _ ℓ k`.

---

### 3. Quantitative large-`n` hypothesis needed for mutual exclusivity in Theorem 1.3 (lines 246–266)

- **Source location**: `arxiv_V2.tex` (`arXiv:2507.17739v2`), Section 1, Theorem 1.3 (lines 246–266), alongside the standing convention on line 172 ("Throughout this paper, we assume that $n$ is sufficiently large").
- **Note**: Theorem 1.3 specifies $m < 2^{-6} \cdot 3^2 \cdot n$ and $s = 900 m$ and concludes that *exactly one* of the symmetric tripartite stability condition (1) or the dominant-color stability condition (2) holds. Under the explicit bound $m < 2^{-6} \cdot 3^2 \cdot n$ alone—and even for arbitrarily large absolute values of $n$ whenever $n < 2 s = 1800 m$—no graph on $n$ vertices contains a matching of size $s$, so every subgraph is vacuously $s$-nearly empty and both (1) and (2) hold simultaneously (as long as $6 \mid n$ or $|V_i|$ lies within $1$ of the target sizes). The inclusive disjunction `(1) ∨ (2)` does hold unconditionally under $m < 2^{-6} \cdot 3^2 \cdot n$, whereas mutual exclusivity requires $n$ to be large relative to $s = 900 m$ (not merely an absolute lower bound on $n$ independent of $m$).
- **Lean counterexample**: `errata_thm_three_colorable_both_hold` in [Counterexamples.lean](Papers/arxiv_2507_17739/Counterexamples.lean) exhibits for every $m \ge 1$ an $n = 600 m$ vertex graph (`prunedDominantThreeGraph`) satisfying $6 \mid n$, $m < 2^{-6} \cdot 3^2 \cdot n$, exact minimum degree $n/2 + 54m$, Hamiltonicity, and color-bias $< m$ on all Hamilton cycles, for which both `HasSymmetricTripartiteStability` and `HasDominantColorStability` hold at $s = 900 m$. (`exists_counterexample_three_colorable_both` in [MainResults.lean](Papers/arxiv_2507_17739/MainResults.lean) gives an additional fixed example at $n = 324$, $m = 1$.)
- **Amended formalization**: In [MainResults.lean](Papers/arxiv_2507_17739/MainResults.lean), `thm_three_colorable_or` and `thm_three_colorable_or_exact` prove `(1) ∨ (2)` directly under $m < 2^{-6} \cdot 3^2 \cdot n$, while `not_hasSymmetricTripartite_and_hasDominantColor`, `thm_three_colorable_xor`, and `thm_three_colorable_xor_exact` prove strict mutual exclusivity (`Xor`) under the explicit bound `64800 * m ≤ Fintype.card V`.

---

### 4. Missing factor of `2` in the Section 2.4 cross-edge upper bound (`arxiv_V2.tex` lines 555–558)

- **Source location**: `arxiv_V2.tex` (`arXiv:2507.17739v2`), Section 2.4, lines 551–562.
- **Note**: In the tripartite case $V(G) = V_0 \cup A(1,2,3) \cup A(2,3,1) \cup A(3,1,2)$, lines 551–558 observe that at least $2(|A(1,2,3)| - 2|V_0|)$ edges of a Hamilton cycle $H$ run between $A(1,2,3)$ and $A(2,3,1) \cup A(3,1,2)$, and compare this against $|A(2,3,1)| + |A(3,1,2)| = n - |A(1,2,3)| - |V_0|$ to write
  $$2(|A(1,2,3)| - 2|V_0|) \le n - |A(1,2,3)| - |V_0|,$$
  deducing $|A(1,2,3)| \le \frac{n}{3} + |V_0|$. Because each vertex in $A(2,3,1) \cup A(3,1,2)$ has degree $2$ (not $1$) in $H$, the number of cross-edges incident to $A(2,3,1) \cup A(3,1,2)$ is bounded above by $2(|A(2,3,1)| + |A(3,1,2)|) = 2(n - |A(1,2,3)| - |V_0|)$, which by itself yields only $|A(1,2,3)| \le \frac{n}{2} + \frac{1}{2}|V_0|$.
- **Lean counterexample**: `errata_sec24_cross_edge_bound` in [Counterexamples.lean](Papers/arxiv_2507_17739/Counterexamples.lean) constructs for every $q \ge 1$ and $m \ge 3$ the shifted complete tripartite graph `shiftedTripartiteGraph q m` on $n = 64800 q m$ vertices (with parts of sizes $n/3 + 1$, $n/3$, $n/3 - 1$ and vertex $0$ pruned to match exact minimum degree $\delta(G) = n/2 + 54m$), proving Hamiltonicity, `colorBias ≤ 2 < m` on every Hamilton cycle, zero bad bowties ($V_0 = \emptyset$), `U = Set.univ` decomposing into the three `typeA` sets, and
  $$n - |A(1,2,3)| - |V_0| = \frac{2n}{3} - 1 < \frac{2n}{3} + 2 = 2(|A(1,2,3)| - 2|V_0|).$$
- **Amended formalization**: `abs_ncard_APart_sub_lt` in [MainResults.lean](Papers/arxiv_2507_17739/MainResults.lean) obtains the sharp upper bound $| |A(1,2,3)| - n/3 | < 31 m$ (more than strong enough for the subsequent bound $60 r m < 900 m$) by counting edges in colors $2$ and $3$ along a Dirac Hamilton cycle via the assumption $d_\chi(H) < m$, matching the color-counting technique of lines 591–608.

---

### 5. Loopless degree adjustment `- 1` on the `r = 2` optimality construction (`arxiv_V2.tex` line 275)

- **Source location**: `arxiv_V2.tex` (`arXiv:2507.17739v2`), Section 1, "A different construction", lines 269–276.
- **Note**: For $r = 2$ and vertex partition $V(G) = V_0 \cup V_1 \cup V_2$ with $|V_0| = t$ and $|V_1| = |V_2| = \frac{n-t}{2}$ where $G[V_0 \cup V_2]$ is a clique, $G[V_1]$ is a clique, and $G[V_0, V_1]$ is complete bipartite, line 275 states $\delta(G) = \frac{n+t}{2}$. In a loopless simple graph, vertices in $V_1$ and $V_2$ have $(|V_0| + |V_2|) - 1 = \frac{n+t}{2} - 1$ neighbors rather than $\frac{n+t}{2}$.
- **Lean counterexample**: `minDegree_errorOptimalityGraph` in [ExtremalConstructions.lean](Papers/arxiv_2507_17739/ExtremalConstructions.lean) and `errata_error_optimality_minDegree_lt` in [Counterexamples.lean](Papers/arxiv_2507_17739/Counterexamples.lean) verify that `(errorOptimalityGraph n t).minDegree = (n + t) / 2 - 1 < (n + t) / 2` whenever $4 \le n - t$ and $2 \mid (n - t)$. All conclusions of the construction—Hamiltonicity for $t \ge 2$ (`isHamiltonian_errorOptimalityGraph`), `colorBias ≤ t / 2` (`colorBias_errorOptimalityColoring_le`), and failure of `HasDominantColorStability` for $16s + 4t \le n$ (`not_hasDominantColorStability_errorOptimality`), establishing asymptotic optimality of the $\Theta(m)$ error term—continue to hold verbatim.

## Source & Attribution

- **Title**: *Optimal stability results on color-biased Hamilton cycles*
- **Author(s)**: Wenchong Chen, Mingyuan Rong, Zixiang Xu
- **Copyright**: Copyright © 2025 Wenchong Chen, Mingyuan Rong, Zixiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.17739 (`arXiv:2507.17739v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2507.17739v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Status

All statements and proofs are verified in Lean 4 (`v4.36.0`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Conditional Hypotheses & Main Results

- **Explicit open-conjecture definition:** `Papers.arxiv_2507_17739.LocalResilienceStabilityConjecture` is an explicit `Prop` definition formalizing Conjecture 3.1 (not assumed globally).
- **Formalized results**:
  - All foundational graph-theoretic and color-discrepancy definitions (`IsNearlyEmpty`, `IsNearlyMonochromatic`, `IsHamiltonCycle`, `colorEdgeCount`, `colorBias`, `Bowtie`, `typeA`, `typeB`, `typeC`, `HasDominantColorStability`, `HasSymmetricTripartiteStability`, `LocalResilienceStabilityConjecture`).
  - The full color-biased Hamilton cycle minimum-degree threshold theorem of Freschi–Hyde–Lada–Treglown and Gishboliner–Krivelevich–Michaeli for all $r \ge 2$ and $0 \le m \le n / (28 r^2)$ (Theorem 1.1, `exists_isHamiltonCycle_colorBias_ge`, and the $m = 0$ Dirac case `exists_isHamiltonCycle_colorBias_ge_zero`).
  - Pósa's Hamiltonian path-forest extension theorem (Lemma 2.1).
  - Single- and multi-bowtie Hamilton cycle switching surgery and bad-bowtie removal (Proposition 2.3).
  - Local vertex classification and global structural dichotomy in bad-bowtie-free induced subgraphs (Propositions 2.4 and 2.5, repaired as documented in [Formalization Notes](#formalization-notes)).
  - Main stability theorem for $r \ge 2$, $r \ne 3$ (Theorem 1.2: `main_thm`, `main_thm_of_eq`, `main_thm_exact`, `main_thm_exact_of_eq`).
  - Three-color stability dichotomy (Theorem 1.3): the inclusive disjunction `(1) ∨ (2)` (`thm_three_colorable_or`, `thm_three_colorable_or_exact` and `_of_eq` variants) holds under the literal display bound $m < 2^{-6} \cdot 3^2 \cdot n$, and mutual exclusivity (`not_hasSymmetricTripartite_and_hasDominantColor`, `thm_three_colorable_xor`, `thm_three_colorable_xor_exact` and `_of_eq` variants) holds under the explicit large-$n$ bound $64800 m \le n$ (see [Formalization Notes](#formalization-notes)).
  - Both extremal constructions from Section 1 (`extremalGeneralGraph`, `extremalThreeGraph`) and the $r = 2$ additive error-term optimality construction (`errorOptimalityGraph`, `not_hasDominantColorStability_errorOptimality`).
  - Joint non-vacuity witnesses inhabiting all theorem hypotheses simultaneously for arbitrarily large $n$ (`Witnesses.lean`) and compiling counterexamples for every source discrepancy (`Counterexamples.lean`).

## Section-to-Module Map

| Source section (`arxiv_V2.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1 (Defs, lines 172–177) & Sec. 3 (Conj. 3.1, lines 711–713) | [Defs.lean](Papers/arxiv_2507_17739/Defs.lean) | `IsNearlyEmpty`, `IsNearlyMonochromatic`, `IsHamiltonCycle`, `colorBias`, `Bowtie`, `typeA`, `typeB`, `typeC`, `HasDominantColorStability`, `HasSymmetricTripartiteStability`, `LocalResilienceStabilityConjecture` |
| Sec. 1 (Thm. 1.1, lines 180–184) | [ColorBiasThreshold.lean](Papers/arxiv_2507_17739/ColorBiasThreshold.lean) | `exists_isHamiltonCycle_colorBias_ge`, `exists_isHamiltonCycle_colorBias_ge_nat`, `exists_isHamiltonCycle_colorBias_ge_of_nonempty`, `exists_isHamiltonCycle_colorBias_ge_of_eq` |
| Sec. 1 (Extremal constructions & $r=2$ optimality, lines 187–228, 268–276) | [ExtremalConstructions.lean](Papers/arxiv_2507_17739/ExtremalConstructions.lean) | `extremalGeneralGraph`, `extremalGeneralColoring`, `extremalThreeGraph`, `extremalThreeColoring`, `errorOptimalityGraph`, `errorOptimalityColoring`, `not_hasDominantColorStability_errorOptimality` |
| Sec. 2.1 (Lemma 2.1, lines 295–299) | [PosaPathForest.lean](Papers/arxiv_2507_17739/PosaPathForest.lean) | `IsVertexDisjointPathUnion`, `include_path_forest_nat`, `include_path_forest`, `include_path_forest_of_eq` |
| Sec. 2.2 (Prop. 2.3, lines 359–405) | [BowtieRemoval.lean](Papers/arxiv_2507_17739/BowtieRemoval.lean) | `Bowtie.exists_isHamiltonCycle_switch`, `exists_isHamiltonCycle_multiBowtie_switch`, `card_disjoint_bad_bowties_le`, `remove_bad_bowties`, `remove_bad_bowties_of_eq` |
| Sec. 2.3 (Props. 2.4 & 2.5, lines 408–539) | [LocalStructure.lean](Papers/arxiv_2507_17739/LocalStructure.lean) | `wingVec`, `local_classification`, `main_structure_ne_three`, `main_structure_three`, `main_structure_dichotomy`, `APart`, `BCPart` |
| Sec. 1 & 2.4 (Thms. 1.1 at $m=0$, 1.2, 1.3; lines 180–184, 233–266, 540–642) | [MainResults.lean](Papers/arxiv_2507_17739/MainResults.lean) | `main_thm`, `main_thm_exact`, `thm_three_colorable_or`, `thm_three_colorable_xor`, `thm_three_colorable_xor_exact`, `not_hasSymmetricTripartite_and_hasDominantColor`, `exists_isHamiltonCycle_colorBias_ge_zero` |
| Intended-domain satisfiability checks | [Witnesses.lean](Papers/arxiv_2507_17739/Witnesses.lean) | `exists_witness_main_thm`, `exists_dominant_witness_thm_three_colorable`, `exists_tripartite_witness_thm_three_colorable` |
| Source discrepancy counterexamples | [Counterexamples.lean](Papers/arxiv_2507_17739/Counterexamples.lean) | `errata_prop_local_not_unique`, `errata_prop_main_structure_swapped_typeB`, `errata_thm_three_colorable_both_hold`, `errata_sec24_cross_edge_bound`, `errata_error_optimality_minDegree_lt` |
| Root export umbrella | [../arxiv_2507_17739.lean](Papers/arxiv_2507_17739/) | Re-exports all nine modules above |

## Dependencies & Building

All declarations use canonical carriers from Mathlib (`SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.Walk.IsHamiltonianCycle`), `TauCeti.Combinatorics.SimpleGraph.Paths`, and the shared graph infrastructure in `PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph` and `PaperLib.Combinatorics.SimpleGraph.Hamiltonian`.

```bash
lake build
```
