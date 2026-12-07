# Neighborhood Balanced $k$-Coloring of Graphs (`arXiv:2509.06003v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Neighborhood Balanced k-Coloring of Graphs*
- **Author(s)**: Maurice Genevieva Almeida, Siddharth Gupta, Ravindra Pawar, Tarkeshwar Singh
- **Copyright**: Copyright © 2026 Maurice Genevieva Almeida, Siddharth Gupta, Ravindra Pawar, Tarkeshwar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06003 (`arXiv:2509.06003v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, necessary conditions, graph-operation constructions (including the `v2` multiplicative direct product theorem for $k_1 k_2$ colors), structural graph-class characterizations, non-heredity and vertex-addition results, and Section 5 $\mathrm{NP}$-completeness via $k$-Proper Coloring ($k \ge 3$) in the compiled LaTeX source of `arXiv:2509.06003v2` (`main.tex`).

Six statement discrepancies identified in the compiled `v2` LaTeX source (see [Formalization Notes](#formalization-notes)) are accompanied by compiling counterexamples and repaired theorems stating the exact hypotheses needed for validity:

1. Signed neighbor-sum criterion $w(v) = 0$ for $k \ge 3$ (`introduction.tex:32-34`).
2. Missing positive-degree condition `0 < r` in regular-graph corollaries (`necessary_conditions.tex:67-82`).
3. Missing `0 < r` in the join of regular $k$-NBC graphs (`main_results.tex:136-138`).
4. Necessity of `1 < n` and redundancy of isolated-vertex exclusion (i) in cycle copy unions (`main_results.tex:259-261`).
5. Coprimality vs. nonzero residue condition (and modulus `2k` vs. `k` in the combined theorem) in arithmetic-progression circulants (`examples_nbc.tex:51-117`).
6. Disjointness, full-color coverage, and non-singleton color classes in $(2k-1)$-vertex addition (`examples_nbc.tex:237-269`).

Section 6 (`conclusion.tex`) poses two open characterization problems (regular $k$-NBC graphs and dependent sets $S$ in copy unions $nG_S$); these are open questions in the source rather than claimed theorems.

## Module Overview

- [`Papers/arxiv_2509_06003.lean`](Papers/arxiv_2509_06003/): Umbrella module importing all eight submodules.
- [`Defs.lean`](Papers/arxiv_2509_06003/Defs.lean): Core definitions (`IsKNBC`, `AdmitsKNBC`, `IsEquallyColored`, `IsRainbow`, `cyclicShift`), bridge to `SimpleGraph.IsNBC`/`SimpleGraph.AdmitsNBC`, isomorphism invariance, signed neighbor sums `oddSignedSum`/`evenSignedSum` (with $K_{2,2}$ counterexamples for $k = 3, 4$), degree divisibility (`isKNBC_dvd_degree`), order lower bound $2k \le |V|$ (`two_mul_le_card_of_admitsKNBC`), divisor reduction (`admitsKNBC_of_dvd`), edge-distribution identities (`mul_sq_crossEdgeCount_eq`, `mul_sq_sameColorEdgeCount_eq`), and regular-graph corollaries (`colorVertexCount_eq_of_regular`, `dvd_card_of_regular`, `sq_dvd_card_edgeFinset_of_regular`).
- [`Operations.lean`](Papers/arxiv_2509_06003/Operations.lean): Lexicographic product (`isKNBC_lexProd_shift`, `admitsKNBC_lexProd`, `admitsKNBC_lexProd_of_equicard`), direct/tensor product (`admitsKNBC_tensorProd` for common $k$ and `tensorProdMulColor`, `isKNBC_tensorProd_mul`, `admitsKNBC_tensorProd_mul` for $k_1 k_2$), Cartesian/box product (`admitsKNBC_boxProd`), strong product (`admitsKNBC_strongProd`), join (`admitsKNBC_join`, `admitsKNBC_join_of_regular`), disjoint union (`admitsKNBC_sum`), and nondisjoint copy union `copyUnion` over independent sets (`admitsKNBC_copyUnion_of_indep`) and dependent sets (`copyUnion_modEq_lcm_of_admitsKNBC`, `one_edge_copyUnion_modEq_sq`).
- [`CycleUnion.lean`](Papers/arxiv_2509_06003/CycleUnion.lean): $2$-NBCs of $C_m$ ($4 \mid m$) (`admitsKNBC_cycleGraph_of_four_dvd`), `IsDependentSet`, `HasOddCycleGaps`, `IsIdealDependentSet`, even induced edge count (`even_card_edgeFinset_induce_of_oddGaps`), counterexamples at $n = 1$ (`cycle_union_n_one_counterexample`) and for condition (i) (`cycle_union_cond_i_counterexample`), and the sharp characterization `admitsKNBC_copyUnion_cycleGraph_iff` plus `admitsKNBC_copyUnion_cycleGraph_of_ideal`.
- [`Classes.lean`](Papers/arxiv_2509_06003/Classes.lean): Complete graphs (`not_admitsKNBC_completeGraph`, `not_admitsKNBC_top_fin`), complete multipartite graphs (`admitsKNBC_completeMultipartiteGraphFin_iff`), non-coprime circulant counterexamples (`circulant_odd_noncoprime_counterexample`, `circulant_even_noncoprime_counterexample`, and `circulant_combined_noncoprime_counterexample` for modulus $2k$), repaired coprime arithmetic-progression circulants (`admitsKNBC_circulant_coprime`, `admitsKNBC_circulant_odd`, `admitsKNBC_circulant_even`, `admitsKNBC_circulant_of_arith`, plus Figure examples $C_{18}(1,3,5)$ and $C_{24}(1,4,7,10)$), and balanced-residue circulants (`admitsKNBC_circulant_balanced_residues`).
- [`Hamming.lean`](Papers/arxiv_2509_06003/Hamming.lean): Hamming graphs $H(d, k)$ (`admitsKNBC_uniformHammingGraph_iff`, hypercube corollary `admitsKNBC_hypercubeGraph_iff`), non-heredity (`exists_induced_embedding_admitsKNBC`, `not_hereditary_admitsKNBC`), and $(2k-1)$-vertex addition (`vertexAddition`, counterexamples, `isKNBC_vertexAddition`, and unequal-color-class corollaries `exists_unequal_colorClasses_of_admitsKNBC`, `exists_unequal_colorClasses`).
- [`ComplexityDefs.lean`](Papers/arxiv_2509_06003/ComplexityDefs.lean): Fixed-$k$ decision language `kNBCLanguage` over `SimpleGraph.FinGraph`, concrete positive/negative non-vacuity witnesses (`completeBalancedBipartiteFin`, `k2FinGraph`, `exists_mem_and_not_mem_kNBCLanguage`), and unconditional $\mathrm{NP}$ membership (`kNBCLanguage_inNP`).
- [`ColoringGadget.lean`](Papers/arxiv_2509_06003/ColoringGadget.lean): `v2` Section 5 (`hardness_results_updated.tex`, figures `GADGET-3NBC.pdf`, `GADGET-4NBC.pdf`, `3PC-3NBC.pdf`) gadget $H_{xy}$ (`pcGadgetGraph`, `pcGadgetGraph_degree_internal`, `pcGadgetGraph_degree_endpoint`), reduction graph $G'$ (`pcToKNBCGraph`, `PCEdge`), colorability equivalence (`admitsKNBC_pcToKNBCGraph_iff`), and $C_5'$ witness (`admitsKNBC_pcToKNBCGraph_cycle5`).
- [`ColoringHardness.lean`](Papers/arxiv_2509_06003/ColoringHardness.lean): `SimpleGraph.FinGraph` reduction `kColorableToKNBC`, graph isomorphism `kColorableToKNBCIso`, membership equivalence `kColorableToKNBC_mem_iff`, deterministic polynomial-time computability `computableInPolyTime_kColorableToKNBC`, $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness from `kColorableLanguage k` for every `k ≥ 3` (`polyTimeManyOneReducible_kColorable_kNBC`, `kNBCLanguage_isNPHard_of_kColorable`, `kNBCLanguage_isNPComplete_of_kColorable`), and separation witnesses (`kColorableToKNBC_yes_witness`, `kColorableToKNBC_no_witness`).

## Verification

Verified under Lean `v4.36.0` (`module` system) using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2509_06003'`

## Formalization Notes

All observations below apply to the compiled LaTeX source of Maurice Genevieva Almeida, Siddharth Gupta, Ravindra Pawar, and Tarkeshwar Singh, *Neighborhood Balanced k-Coloring of Graphs* (`arXiv:2509.06003v2`). Each item includes a compiling Lean counterexample under the standing assumptions of the source together with the repaired theorem.

### 1. Signed neighbor sum $w(v) = 0$ for $k \ge 3$ (`introduction.tex:32-34`)

- **Source statement**: After identifying $(2k+1)$ colors with $\{-k, \dots, 0, \dots, k\}$ and $2k$ colors with $\{-k, \dots, -1, 1, \dots, k\}$ and setting $w(v) = \sum_{u \in N(v)} c(u)$, `introduction.tex:34` states: *"Thus, G admits a neighborhood-balanced $k$-coloring if and only if $w(v) = 0$ for all $v \in V(G)$."*
- **Discrepancy and counterexample**: While $w(v) = 0$ everywhere is necessary (`oddSignedSum_eq_zero_of_isKNBC`, `evenSignedSum_eq_zero_of_isKNBC` in [`Defs.lean`](Papers/arxiv_2509_06003/Defs.lean)) and sufficient for $k = 2$ colors (`isKNBC_two_iff_evenSignedSum_eq_zero`), it is not sufficient for $\ge 3$ colors. On the complete bipartite graph $K_{2,2}$ (which is $2$-regular), assigning one vertex of each part $+1$ and the other $-1$ gives $w(v) = 0$ at every vertex for both $3$-colorings (`signedSum_zero_not_sufficient_three`) and $4$-colorings (`signedSum_zero_not_sufficient_four`), even though $2$ is divisible by neither $3$ nor $4$ and $K_{2,2}$ admits neither a $3$-NBC nor a $4$-NBC.

### 2. Missing positive-degree condition `0 < r` in regular-graph corollaries (`necessary_conditions.tex:67-82`)

- **Source statement**: Corollaries `\label{th: regular graphs necessary condition}` and `\label{order and size condition}` state that if an $r$-regular graph $G$ admits a $k$-NBC, then $|V_i| = |V(G)|/k$, $|V(G)| \equiv 0 \pmod{k}$, and $|E(G)| \equiv 0 \pmod{k^2}$, without assuming $r > 0$.
- **Discrepancy and counterexample**: At $r = 0$, the edgeless graph $E_3 = \overline{K_3}$ is $0$-regular and admits the $2$-NBC $(0, 0, 1)$, yet $|V_0| = 2 \ne 1 = |V_1|$ and $2 \nmid 3$ (`regular_zero_unequal_classes_counterexample` and `regular_zero_order_counterexample` in [`Defs.lean`](Papers/arxiv_2509_06003/Defs.lean)). (The size divisibility $k^2 \mid |E(G)|$ holds unconditionally even when $r = 0$, proved in `sq_dvd_card_edgeFinset_of_regular`.)
- **Repair**: Adding `hr : 0 < r` yields `colorVertexCount_eq_of_regular`, `mul_colorVertexCount_eq_card_of_regular`, `colorVertexCount_rat_eq_of_regular`, and `dvd_card_of_regular` in [`Defs.lean`](Papers/arxiv_2509_06003/Defs.lean).

### 3. Missing `0 < r` in the join of regular $k$-NBC graphs (`main_results.tex:136-138`)

- **Source statement**: The corollary following `\label{th:join}` states that if $G$ and $H$ are both regular graphs admitting a $k$-NBC, then their join $G + H$ admits a $k$-NBC.
- **Discrepancy and counterexample**: Because its proof invokes `\label{th: regular graphs necessary condition}`, it also requires positive regularity degree. Taking $G = H = E_3$ (which is $0$-regular and admits a $2$-NBC) yields $E_3 + E_3 \cong K_{3,3}$, which is $3$-regular and admits no $2$-NBC (`join_regular_zero_counterexample` in [`Operations.lean`](Papers/arxiv_2509_06003/Operations.lean)).
- **Repair**: Assuming `0 < r₁` and `0 < r₂` yields `admitsKNBC_join_of_regular` in [`Operations.lean`](Papers/arxiv_2509_06003/Operations.lean).

### 4. Cycle copy unions: `n = 1` and condition (i) (`main_results.tex:259-261`)

- **Source statement**: Theorem `\label{th: unionoverdepsetcycle}` states that for odd $n$ and $m \equiv 0 \pmod{4}$, the copy union $n(C_m)_S$ over a dependent set $S$ admits a $2$-NBC if and only if $S$ is an ideal dependent set (requiring (i) no isolated vertices in $C_m\langle S \rangle$, (ii) odd gaps between consecutive components, and (iii) if one component, an even path).
- **Discrepancy and counterexamples**:
  - **The case $n = 1$**: Since $n = 1$ is odd and $1(C_m)_S \cong C_m$ (`copyUnion_one_iso`), taking $m = 4$ and $S = \{0, 1\}$ yields a nonempty proper non-ideal dependent set whose $1$-copy union is $C_4$ and therefore admits a $2$-NBC (`cycle_union_n_one_counterexample` in [`CycleUnion.lean`](Papers/arxiv_2509_06003/CycleUnion.lean)).
  - **Redundancy of condition (i) for odd $n > 1$**: Even when $1 < n$ is odd, isolated vertices in $C_m\langle S \rangle$ do not prevent $n(C_m)_S$ from admitting a $2$-NBC. Taking $n = 3$, $m = 8$, and $S = \{0, 1, 2, 4\}$, vertex $4$ is isolated in $C_8\langle S \rangle$ (so $S$ fails condition (i) and is not ideal), yet the cyclic gaps between consecutive vertices of $S$ are $1$ and $3$ (both odd) and $3(C_8)_S$ admits a $2$-NBC (`cycle_union_cond_i_counterexample` in [`CycleUnion.lean`](Papers/arxiv_2509_06003/CycleUnion.lean)).
- **Repair**: For odd `1 < n`, `4 ≤ m` with `4 ∣ m`, and any nonempty dependent set $S$, `admitsKNBC_copyUnion_cycleGraph_iff` ([`CycleUnion.lean`](Papers/arxiv_2509_06003/CycleUnion.lean)) proves `AdmitsKNBC (copyUnion (cycleGraph m) S n) 2 ↔ HasOddCycleGaps m S` (without condition (i)), while `admitsKNBC_copyUnion_cycleGraph_of_ideal` establishes sufficiency of ideal dependent sets for all odd $n \ge 1$.

### 5. Congruence vs. coprimality for arithmetic-progression circulants (`examples_nbc.tex:51-117`)

- **Source statement**: Lemmas `\label{circ4k+2}` (`examples_nbc.tex:51-54`) and `\label{circ4k}` (`examples_nbc.tex:86-89`) state that if $1 \le a_1 < \dots < a_m < n/2$, $m \mid n$, $a_{i+1} - a_i \equiv p \pmod{m}$, and $p \not\equiv 0 \pmod{m}$, then $C_n(a_1, \dots, a_m)$ admits an $m$-NBC (with $m = 2k + 1$ or $m = 2k$). The combined theorem (`examples_nbc.tex:114-117`) further retains `2k` in the modulus (`n ≡ 0 (mod 2k)`, `a_{i+1} - a_i ≡ p (mod 2k)`, `p ≢ 0 (mod 2k)`) for $k$ generators.
- **Discrepancy and counterexamples**: The proof requires $p$ to generate all residues modulo the palette size, which fails when the modulus is composite and $1 < \gcd(p, \cdot)$, and also fails under the `2k` modulus in the combined theorem:
  - **Odd palette**: For $k = 4$ ($2k+1 = 9$), $n = 63$, $p = 3 \not\equiv 0 \pmod{9}$, and generators $a_i = 3i$ ($1 \le i \le 9$), the circulant graph $C_{63}(3, 6, \dots, 27)$ satisfies all stated hypotheses, yet its subgraph induced on $\{u \in \mathbb{Z}_{63} : 3 \mid u\}$ is a $21$-vertex $18$-regular connected component with $9 \nmid 21$, so the graph admits no $9$-NBC (`circulant_odd_noncoprime_counterexample` in [`Classes.lean`](Papers/arxiv_2509_06003/Classes.lean)).
  - **Even palette**: For $k = 2$ ($2k = 4$), $n = 20$, $p = 2 \not\equiv 0 \pmod{4}$, and generators $(1, 3, 5, 7)$, $C_{20}(1, 3, 5, 7)$ satisfies all stated hypotheses, yet it is $8$-regular and bipartite between even and odd residues, so double-counting edges from color-$0$ even vertices forces $8 |V_0 \cap \mathrm{Even}| = 20$, impossible (`circulant_even_noncoprime_counterexample` in [`Classes.lean`](Papers/arxiv_2509_06003/Classes.lean)).
  - **Combined theorem (`examples_nbc.tex:114-117`)**: Retaining `2k` instead of `k` in the hypotheses gives the $3$-generator counterexample $C_{24}(3, 6, 9)$ at $k = 3$, $2k = 6$, $p = 3$, whose `u.val % 3 = 0` connected component has $8$ vertices, degree $6 > 0$, and $3 \nmid 8$, admitting no $3$-NBC (`circulant_combined_noncoprime_counterexample` in [`Classes.lean`](Papers/arxiv_2509_06003/Classes.lean)).
- **Repair**: Replacing $p \not\equiv 0 \pmod{\cdot}$ by `Nat.Coprime p _` (and using modulus `k` in the combined theorem) yields `admitsKNBC_circulant_coprime`, `admitsKNBC_circulant_odd`, `admitsKNBC_circulant_even`, and `admitsKNBC_circulant_of_arith` in [`Classes.lean`](Papers/arxiv_2509_06003/Classes.lean).

### 6. Hypotheses of $(2k-1)$-vertex addition and unequal color classes (`examples_nbc.tex:237-269`)

- **Source statement**: Definition `\label{def:vertexaddition}` (`examples_nbc.tex:237-240`) and Proposition `\label{vertexaddition}` (`examples_nbc.tex:256-258`) state only that $c(u_i) = c(v_i)$ for $1 \le i \le k$, without requiring that $u_i$ and $v_i$ be distinct or that the $k$ pairs cover all $k$ colors. In addition, the proof of the subsequent corollary (`examples_nbc.tex:264-269`) applies $(2k-1)$-vertex addition directly to an arbitrary $k$-NBC graph $G$.
- **Discrepancy and counterexamples**:
  - **Non-disjoint attachments**: On $C_4$ colored $(0, 0, 1, 1)$ with $u = v = [0, 2]$, vertex $0$ acquires degree $5$ (odd), so the resulting graph admits no $2$-NBC (`vertexAddition_nondisjoint_counterexample` in [`Hamming.lean`](Papers/arxiv_2509_06003/Hamming.lean)).
  - **Incomplete color coverage**: Even with pairwise distinct vertices $u = [0, 1]$ and $v = [4, 5]$ on $C_8$ colored $(0, 0, 1, 1, 0, 0, 1, 1)$, every attachment vertex has color $0$, so the new apex $w$ has $4$ neighbors of color $0$ and $0$ of color $1$ (`vertexAddition_incomplete_colors_counterexample` in [`Hamming.lean`](Papers/arxiv_2509_06003/Hamming.lean)).
  - **Direct application in the corollary proof**: On $E_2$ with coloring $(0, 1)$, each color class is a singleton, so no pairs $u_i \ne v_i$ with $c(u_i) = c(v_i) = i$ exist directly in $E_2$ (`vertexAddition_corollary_proof_counterexample` in [`Hamming.lean`](Papers/arxiv_2509_06003/Hamming.lean)).
- **Repair**: Requiring `c (u i) = i`, `c (v i) = i`, and `u i ≠ v i` for all `i : Fin k` yields `isKNBC_vertexAddition`, and taking the disjoint union `G ⊕g uniformHammingGraph k k` before iterating vertex additions supplies $\ge 2$ vertices in every color class and proves `exists_unequal_colorClasses_of_admitsKNBC` ([`Hamming.lean`](Papers/arxiv_2509_06003/Hamming.lean)).
