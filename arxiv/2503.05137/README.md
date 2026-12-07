# Small Noise Limits of Markov Chains and the PageRank (`arXiv:2503.05137v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Vivek S. Borkar, S. Sowmya, and Raghavendra Tripathi, *"Small noise limits of Markov chains and the PageRank"*, `arXiv:2503.05137v2` (`main-2.tex`, dated 2025-06-22), together with compiling finite-state Markov chain counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean) and amended theorems in [`ZeroNoiseLimit.lean`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean), [`TreeExpansion.lean`](Papers/arxiv_2503_05137/TreeExpansion.lean), and [`Examples.lean`](Papers/arxiv_2503_05137/Examples.lean).

---

### 1. Uniform Zero-Noise PageRank Limit (Theorem 2.2, Proposition 3.1, and Section 3 Proof)

#### Source Location
`main-2.tex`, `arXiv:2503.05137v2` (2025-06-22): Section 2, Theorem 2.2 (lines 446--454) and Section 3, Proposition 3.1 (lines 510--516, and proof lines 493--549).

#### Note
Theorem 2.2 states that for any reducible Markov chain $P$ on $S = \{1, \ldots, n\}$ with closed communicating classes $C_1, \ldots, C_m$ and uniform perturbation $P_\varepsilon = (1 - \varepsilon)P + \frac{\varepsilon}{n}\mathbf{1}\mathbf{1}^{\mathsf{T}}$, the unique stationary distribution $\pi^{(\varepsilon)}$ satisfies $\lim_{\varepsilon \to 0} \pi^{(\varepsilon)}(v) = \pi_k(v)/m$ for every $v \in C_k$ and $\lim_{\varepsilon \to 0} \pi^{(\varepsilon)}(C_k) = 1/m$.

Two factors prevent the limiting class mass from being uniform $1/m$ in general:
1. **Unequal class cardinalities**: In Section 3, compressing each closed class $C_j$ to a reduced node $c_j$ treats inter-class $\varepsilon$-edges into $c_j$ as having total weight $\varepsilon/n$, whereas an arborescence edge leaving the root $x_\ell \in C_\ell$ may enter any of the $|C_j|$ vertices in $C_j$, contributing total weight $|C_j|\varepsilon/n$.
2. **Asymmetric absorption from transient states**: When the set $T = S \setminus \bigcup_{k=1}^m C_k$ of transient states is nonempty, an $\varepsilon$-edge from $x_\ell \in C_\ell$ into $t \in T$ followed by $P$-edges in $T$ into $C_j$ also occurs at leading order $\varepsilon^{m-1}$, adding $\sum_{t \in T} h(t, j)$ to the effective weight of $C_j$, where $h(t, j)$ is the probability that $P$ starting from $t \in T$ is absorbed into $C_j$.

#### Compiling Counterexamples
- [`erratum_thmMain_unequalClasses`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean): A $3$-state chain (`Fin 3`) with closed communicating classes $C_0 = \{0\}$ and $C_1 = \{1, 2\}$ and no transient states, for which $P_\varepsilon$ is doubly stochastic and irreducible with $\pi^{(\varepsilon)} \equiv (1/3, 1/3, 1/3)$, so $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(C_0) = 1/3 \neq 1/2$ and $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(C_1) = 2/3 \neq 1/2$ (for both root $0$ and root $1$, the total rooted arborescence weight sum equals $\varepsilon(2 - \varepsilon)/3$, whereas the Section 3 display at lines 527--531 evaluates to $\frac{2}{3}\varepsilon(1 - \varepsilon)$ at root $0$ and $\frac{1}{3}\varepsilon(1 - \varepsilon)$ at root $1$, differing by $\varepsilon/3$ even at leading order $O(\varepsilon)$ at root $1$).
- [`erratum_thmMain_transientAsymmetry`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean): A $3$-state chain (`Fin 3`) whose closed communicating classes $C_0 = \{0\}$ and $C_1 = \{1\}$ both have cardinality $1$ while transient state $2$ transitions deterministically to $0$, giving $\pi^{(\varepsilon)} = (2/3 - \varepsilon/3, 1/3, \varepsilon/3) \to (2/3, 1/3, 0)$ as $\varepsilon \downarrow 0$.

#### Amended Statement
For any finite row-stochastic matrix $P$ on $S$ with closed communicating classes $C_1, \dots, C_m$ and transient set $T$,
$$\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(v) = \frac{|C_k| + \sum_{t \in T} h(t, k)}{|S|}\,\pi_k(v) \quad (v \in C_k), \qquad \lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(C_k) = \frac{|C_k| + \sum_{t \in T} h(t, k)}{|S|}.$$
When $T = \emptyset$ and $|C_1| = \dots = |C_m|$ (or more generally when $|C_k| + \sum_{t \in T} h(t, k)$ is independent of $k$), the limit reduces to $\pi_k(v)/m$ and $1/m$ ([`tendsto_perturbedStationary_uniform`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean), [`tendsto_perturbedStationary_uniform_noTransient`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean), [`tendsto_perturbedStationary_uniform_equalSize`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean), and [`treeWeightSum_perturbed_expansion`](Papers/arxiv_2503_05137/TreeExpansion.lean)).

---

### 2. General Zero-Noise Limit, Aggregated Matrix, and Skeleton Product (Theorem 2.3, Remark 2.4, Proposition 4.1, and Section 4)

#### Source Location
`main-2.tex`, `arXiv:2503.05137v2` (2025-06-22): Section 2, Theorem 2.3 (lines 457--469) and Remark 2.4(1) & (3) (lines 471--476), and Section 4, Proposition 4.1 (lines 614--619) and skeleton-product identity (line 628).

#### Discrepancies
1. **Uniform vs. stationary class weighting**: Even when $T = \emptyset$ and all closed classes have equal cardinality, the exit vertex $x_i \in C_i$ in a minimal-exit spanning in-arborescence is the root of an internal spanning in-arborescence on $C_i$, whose weight sum is proportional to $\pi_i(x_i)$ rather than the uniform weight $1/|C_i|$. Moreover, when $T \neq \emptyset$, $\varepsilon$-transitions from $C_i$ into $T$ are routed into $C_j$ via the absorption probabilities $h(t, j)$. Consequently, the governing $m \times m$ aggregated stochastic matrix is
   $$\widehat{\Gamma}(i, j) = \sum_{x \in C_i} \pi_i(x)\Biggl(\sum_{y \in C_j} Q(x, y) + \sum_{t \in T} Q(x, t) h(t, j)\Biggr)$$
   rather than $\Gamma_Q(i, j) = \frac{1}{|C_i|}\sum_{x \in C_i, y \in C_j} Q(x, y)$.
2. **Stochasticity of $\Gamma_Q$ and irreducibility vs. unichainity with transient states**: When $T \neq \emptyset$, $\Gamma_Q$ fails to be row-stochastic whenever $Q$ assigns positive probability from $C_i$ into $T$. Conversely, if $Q(x, T) = 0$ for all $x \in \bigcup_k C_k$ and $\Gamma_Q$ is stochastic and irreducible, $P_\varepsilon = (1 - \varepsilon)P + \varepsilon Q$ assigns zero transition probability from $\bigcup_k C_k$ into $T$ and is therefore unichain (hence still has a unique stationary distribution) rather than irreducible.
3. **Section 4 skeleton-product identity (line 628)**: The displayed identity $|h|_{\Gamma} = \sum_{(x_1, \dots, x_M)} (\prod_k |C_k|)^{-1} \prod_{(u, v) \in h} Q(x_u, x_v)$ omits the independent sum over destination vertices in $C_v$ whenever an arborescence $h$ contains a vertex $v$ with at least two incoming edges.

#### Compiling Counterexamples
- [`erratum_thmGeneral_unweightedGamma`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean): A $4$-state chain (`Fin 4`) with equal-size closed classes $C_0 = \{0, 1\}$ and $C_1 = \{2, 3\}$, no transient states, and stochastic $Q$ such that $\Gamma_Q$ has all entries $1/2$ (irreducible with $\pi_{\Gamma_Q} = (1/2, 1/2)$) and $P_\varepsilon$ is irreducible for all $\varepsilon \in (0, 1)$, yet $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(0) = 2/9 \neq 1/3 = \pi_0(0)\pi_{\Gamma_Q}(0)$ and $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(C_0) = 1/3 \neq 1/2$.
- [`erratum_remark_irreducible_and_stochastic_transient`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean): $3$-state chains with transient state $2$ demonstrating both an irreducible $\Gamma_{Q_1}$ whose perturbation $P_\varepsilon$ is reducible for all $\varepsilon \in (0, 1)$, and a stochastic $Q_2$ whose $\Gamma_{Q_2}$ fails row-stochasticity.
- [`erratum_sec5_skeletonProduct_identity`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean): A $4$-state partition $\{0, 1\}, \{2\}, \{3\}$ with a $3$-vertex star arborescence showing that both sides of the Section 4 skeleton-product identity differ.

#### Amended Statements
- When $\widehat{\Gamma}$ is unichain (in particular, when $\widehat{\Gamma}$ is irreducible), $P_\varepsilon$ is unichain for all $\varepsilon \in (0, 1)$ (and irreducible when $T = \emptyset$ and $\widehat{\Gamma}$ is irreducible) and $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(v) = \pi_k(v)\pi_{\widehat{\Gamma}}(k)$ for $v \in C_k$, while $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(t) = 0$ for $t \in T$ ([`tendsto_perturbedStationary_general`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean), [`tendsto_perturbedStationary_general_of_isIrreducible`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean), [`tendsto_personalizedPageRank`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean)).
- When $T = \emptyset$ and either every $\pi_i$ is uniform on $C_i$ or $x \mapsto \sum_{y \in C_j} Q(x, y)$ is constant on each $C_i$ (which includes block-constant $Q$ and personalized PageRank $Q = \mathbf{1}\nu^{\mathsf{T}}$ supported on $\bigcup_k C_k$), $\widehat{\Gamma} = \Gamma_Q$ and the unweighted formula holds verbatim ([`tendsto_perturbedStationary_unweighted`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean), [`sum_minimalExitArb_leadingWeight`](Papers/arxiv_2503_05137/TreeExpansion.lean)).

---

### 3. Node-Weighted Bradley--Terry Random Walk (Section 5, Example 5.2)

#### Source Location
`main-2.tex`, `arXiv:2503.05137v2` (2025-06-22): Section 5, Example 5.2 (lines 694--696).

#### Note
For the node-weighted Bradley--Terry transition matrix $P(i, j) = w_j / W(i)$ ($W(i) = \sum_{k \in N(i)} w_k$, $w_i > 0$), Example 5.2 states that $\pi(i)$ is proportional to $\sum_{A \in H_i} W(i) / \prod_{j \in L(A)} w_j$, where $L(A)$ is the set of leaves (in-degree $0$ vertices) of the in-arborescence $A$.

In an in-arborescence $A$ rooted at $i$, each non-root vertex $u \neq i$ contributes $w_{A(u)}$ to the numerator of $|A|$, so each vertex $v \in S$ appears with exponent $\mathrm{inDeg}_A(v)$. Writing $\prod_{v \in S} w_v^{\mathrm{inDeg}_A(v)} = \bigl(\prod_{v \in S} w_v\bigr) \cdot \frac{\prod_{v \notin L(A)} w_v^{\mathrm{inDeg}_A(v) - 1}}{\prod_{j \in L(A)} w_j}$ produces an extra factor $w_v^{\mathrm{inDeg}_A(v) - 1}$ at every internal vertex $v \notin L(A)$ with $\mathrm{inDeg}_A(v) \ge 2$.

#### Compiling Counterexample
- [`erratum_example2_bradleyTerry_star`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean): On the complete loopless digraph on `Fin 3` with node weights $w = (2, 1, 1)$, the unique stationary distribution is $\pi = (2/5, 3/10, 3/10)$, whereas $\sum_{A \in H_i} W(i) / \prod_{j \in L(A)} w_j = 6$ for all $i \in \{0, 1, 2\}$, which normalizes to $(1/3, 1/3, 1/3)$.

#### Amended Statement
For any irreducible node-weighted Bradley--Terry walk with positive weights $w$, $\pi(r)$ is proportional to
$$\sum_{A \in H_r} \frac{W(r) \prod_{v \notin L(A)} w_v^{\mathrm{inDeg}_A(v) - 1}}{\prod_{j \in L(A)} w_j},$$
which reduces to $\sum_{A \in H_r} W(r) / \prod_{j \in L(A)} w_j$ whenever every active in-arborescence $A$ has $\mathrm{inDeg}_A(v) \le 1$ for all $v \in S$ (such as directed paths) ([`arborescenceWeight_btNodeMatrix_repaired`](Papers/arxiv_2503_05137/Examples.lean), [`stationary_btNodeMatrix_repaired`](Papers/arxiv_2503_05137/Examples.lean), [`stationary_btNodeMatrix_of_noBranching`](Papers/arxiv_2503_05137/Examples.lean)).

## Source & Attribution

- **Title**: *Small noise limits of Markov chains and the PageRank*
- **Author(s)**: Vivek S Borkar, S Sowmya, Raghavendra Tripathi
- **Copyright**: Copyright © 2025 Vivek S Borkar, S Sowmya, Raghavendra Tripathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05137 (`arXiv:2503.05137v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers the compiled mathematical content of Vivek S. Borkar, S. Sowmya, and Raghavendra Tripathi, *"Small noise limits of Markov chains and the PageRank"*, `arXiv:2503.05137v2` (`main-2.tex`, dated 2025-06-22).

All definitions, theorems, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproved assumptions.

### Scope Notes
1. **General and Uniform Zero-Noise PageRank Limits (`ZeroNoiseLimit.lean`)**: Formalizes the singular perturbation $P_\varepsilon = (1 - \varepsilon)P + \varepsilon Q$ on finite state spaces for arbitrary reducible row-stochastic matrices $P$ (including chains with transient states $T$ and closed communicating classes $C_1, \dots, C_m$ of arbitrary cardinalities). Proves the repaired general zero-noise limit $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(v) = \pi_k(v)\pi_{\widehat{\Gamma}}(k)$ ($v \in C_k$) and $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(t) = 0$ ($t \in T$) for the stationary-weighted and absorption-adjusted aggregated matrix $\widehat{\Gamma}$, the repaired uniform PageRank limit $\lim_{\varepsilon \downarrow 0} \pi^{(\varepsilon)}(v) = \frac{|C_k| + \sum_{t \in T} h(t, k)}{|S|}\pi_k(v)$, personalized PageRank limits, and exact sufficient conditions under which the source preprint's unweighted class-average formulas hold verbatim.
2. **Arborescence Polynomial Expansion (`TreeExpansion.lean`)**: Formalizes the combinatorial bijection decomposing minimal-exit spanning in-arborescences and the leading-order $\varepsilon^{m-1}$ polynomial expansion of total rooted in-arborescence weights in the regime without transient states (`D.transientSet = ∅`), along with a direct derivation of the zero-noise limit via the Markov Chain Tree Theorem.
3. **Examples & Statement Discrepancies (`Examples.lean`, `ErrataCounterexamples.lean`, `## Formalization Notes`)**: Formalizes the simple random walk and node/edge-weighted Bradley--Terry random walk models, together with compiling finite Markov chain counterexamples and repairs for the unqualified statements in `arXiv:2503.05137v2` (documented in `## Formalization Notes`).

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries & Markov Chain Tree Theorem) | [`ClosedClasses.lean`](Papers/arxiv_2503_05137/ClosedClasses.lean) | `markovChainTree_stationary_eq`, `IsClosedClass`, `classStationary`, `ClosedClassDecomposition`, `exists_closedClassDecomposition`, `absorptionProb`, `absorptionProb_harmonic`, `stationary_decomposition` |
| Section 2 (Main Zero-Noise Limit Theorems & Remarks) | [`ZeroNoiseLimit.lean`](Papers/arxiv_2503_05137/ZeroNoiseLimit.lean) | `perturbedMatrix`, `weightedAggMatrix`, `unweightedAggMatrix`, `isUnichain_perturbedMatrix`, `tendsto_perturbedStationary_general`, `tendsto_perturbedStationary_unweighted`, `tendsto_personalizedPageRank`, `tendsto_perturbedStationary_uniform`, `tendsto_perturbedStationary_uniform_equalSize` |
| Sections 3--4 (Arborescence Decomposition & Polynomial Expansion) | [`TreeExpansion.lean`](Papers/arxiv_2503_05137/TreeExpansion.lean) | `exitVertices`, `MinimalExitArb`, `minimalExitArbEquiv`, `aggMatrixNoT`, `leadingArbCoeff`, `sum_minimalExitArb_leadingWeight`, `treeWeightSum_perturbed_expansion`, `tendsto_stationary_via_treeWeightSum` |
| Section 5 (PageRank & Bradley--Terry Examples) | [`Examples.lean`](Papers/arxiv_2503_05137/Examples.lean) | `srwMatrix`, `arborescenceWeight_srwMatrix`, `stationary_srwMatrix_eq`, `btNodeMatrix`, `arborescenceWeight_btNodeMatrix_repaired`, `stationary_btNodeMatrix_repaired`, `stationary_btNodeMatrix_of_noBranching`, `btEdgeMatrix`, `isStochasticMatrix_btEdgeMatrix` |
| Discrepancy Witnesses | [`ErrataCounterexamples.lean`](Papers/arxiv_2503_05137/ErrataCounterexamples.lean) | `erratum_thmMain_unequalClasses`, `erratum_thmMain_transientAsymmetry`, `erratum_thmGeneral_unweightedGamma`, `erratum_remark_irreducible_and_stochastic_transient`, `erratum_sec5_skeletonProduct_identity`, `erratum_example2_bradleyTerry_star` |
