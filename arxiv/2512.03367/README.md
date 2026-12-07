# Pairs of Eventually Constant Maps and Nilpotent Pairs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Weixi Chen, Mee Seong Im, Mikhail Khovanov, Catherine Lillja, and Nicolas Rugo**, *Pairs of eventually constant maps and nilpotent pairs* (`arXiv:2512.03367v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorem axioms.

## Formalization Notes

The notes below record one typographical subscript discrepancy in a displayed statement of
*Pairs of eventually constant maps and nilpotent pairs* (`arXiv:2512.03367v1`, submitted
2025-12-03), together with its formal verification and intended statement in Lean 4.

### 1. Proposition 3.10 (`main.tex`, lines 671–681): Left-Hand Side Subscript $\mathcal{N}_{m,n;r}$ vs. $\mathcal{N}_{m,n}$

- **Source location**: Section 3.3, Proposition 3.10 (`main.tex`,
  lines 671–676, in `arXiv:2512.03367v1`).
- **Printed statement**:
  > Equation (4) can also be written as
  > $$\mathcal{N}_{m,n;r} = \sum_{T \in \mathrm{Hom}(V, W)} q^{mn - \mathrm{rank}(T)}.$$
- **Context and discrepancy**: In Lemma 3.8 (`\label{lemma_no_rank_r_linear_maps}`, line 613),
  $\mathcal{N}_{m,n;r}$ is defined as the number of rank-$r$ linear maps $V \to W$, whereas in line
  620 and Equation (4) (`\label{eqn_nilpotent_pairs_Fq}`, line 630), $\mathcal{N}_{m,n} =
  |\mathcal{N}(V, W)|$ denotes the total number of nilpotent pairs $(f, g)$. Both the introductory
  sentence of Proposition 3.10 ("Equation (4) can also be written as...") and its proof (lines
  678–681, which regroups the sum $\sum_{r=0}^{\min\{m,n\}} q^{mn-r} \mathcal{N}_{m,n;r}$ over
  individual maps $T \in \mathrm{Hom}(V, W)$ of rank $r$) show that the intended left-hand side is
  $\mathcal{N}_{m,n}$, with the `;r` subscript carried over typographically from Lemma 3.8.
- **Concrete counterexample to the literal subscript**: Take $K = \mathbb{F}_2$ ($q = 2$) and
  $V = W = \mathbb{F}_2^1$ ($m = n = 1$), which satisfy all standing assumptions of Section 3.3.
  Then $\mathrm{Hom}_{\mathbb{F}_2}(V, W)$ consists of the zero map (rank $0$, weight $2^{1-0} = 2$)
  and the identity map (rank $1$, weight $2^{1-1} = 1$), so the right-hand side equals $2 + 1 = 3 =
  \mathcal{N}_{1,1}$. Meanwhile $\mathcal{N}_{1,1;0} = 1$, $\mathcal{N}_{1,1;1} = 1$, and
  $\mathcal{N}_{1,1;r} = 0$ for all $r \ge 2$, so $\mathcal{N}_{1,1;r} \ne 3$ for every
  $r \in \mathbb{N}$. This separation is proved in
  `Papers.arxiv_2512_03367.rankLinearMapCount_ne_sum_pow_sub_finrank_range_witness` in
  `Papers/arxiv_2512_03367/FiniteFieldPairCounts.lean`.
- **Formalized statement**: Replacing $\mathcal{N}_{m,n;r}$ on the left-hand side by
  $\mathcal{N}_{m,n} = |\mathcal{N}(V, W)|$ yields the exact identity
  $$|\mathcal{N}(V, W)| = \sum_{T \in \mathrm{Hom}_K(V, W)} q^{mn - \mathrm{rank}(T)},$$
  formalized for all finite fields $K$ and finite-dimensional $K$-vector spaces $V, W$ as
  `Papers.arxiv_2512_03367.natCard_nilpotentPair_eq_sum_pow_sub_finrank_range` in
  `Papers/arxiv_2512_03367/FiniteFieldPairCounts.lean`.

## Source & Attribution

- **Title**: *Pairs of eventually constant maps and nilpotent pairs*
- **Author(s)**: Weixi Chen, Mee Seong Im, Mikhail Khovanov, Catherine Lillja, Nicolas Rugo
- **Copyright**: Copyright © 2025 Weixi Chen, Mee Seong Im, Mikhail Khovanov, Catherine Lillja, Nicolas Rugo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03367 (`arXiv:2512.03367v1`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, proposition, lemma, corollary, and quantitative remark in the compiled preprint (`arXiv:2512.03367v1`, Sections 1–4 and Figures 1–3) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2512_03367`:

- **Section 2 — Eventually constant pairs of maps of sets**:
  - Tree and bipartite graph characterizations (`isTree_iff_unique_simple_path`, `spanningTree_iff_maximal_isAcyclic`, `isBipartite_iff_even_cycles`).
  - Eventually constant maps and pairs (`IsEventuallyConstant`, `IsEventuallyConstantPair`), unique fixed-point and final-pair structure, Cayley's formula `m ^ (m - 2)` (`natCard_unrootedTrees`, Lemma 2.1), spanning-tree count `m ^ (n - 1) * n ^ (m - 1)` for `completeBipartiteGraph X Y` via Kirchhoff's Matrix-Tree Theorem (`natCard_spanningTree_completeBipartiteGraph`, Lemma 2.2), bijection with pointed spanning trees (`eventuallyConstantPairEquivPointedSpanningTree`, Lemma 2.4), exact count $m^{n-1} n^{m-1} (m + n - 1)$ (`natCard_eventuallyConstantPairs`, Theorem 2.3), and uniform probability $(m + n - 1) / (mn)$ (`prob_eventuallyConstantPair`, Corollary 2.5).
- **Section 3.1 — Linear algebra of pairs of vector spaces**:
  - Canonical bijections between linear maps and complementary subspaces (`homEquivComplements`, `homEquivInternalComplements`, Lemma 3.1), composite bijectivity (`bijective_comp_iff_bijective_both`, Lemma 3.2), two-space Fitting decomposition (`pairFittingEquiv`, Lemma 3.3), and ordered-basis isomorphism equivalences (`basisEquivLinearEquivPi`, `basisPairEquivLinearEquivPair`, Lemma 3.4 and Corollary 3.5).
- **Section 3.2 — Nilpotent pairs, balanced vectors, and two-space Leinster bijection**:
  - Nilpotent pairs $(f : V \to W, g : W \to V)$, cyclic Krylov subspaces $T[v]$, balanced and unbalanced vectors (`IsBalanced`, `IsUnbalanced`, Figure 2), the four-step two-space Leinster bijection $\{ (f, g, v_b) \} \simeq \mathrm{Hom}_K(V, W) \times \mathrm{Hom}_K(W, V)$ over any field $K$ (`balancedTripleEquivHomPair`, Theorem 3.6), and equality of average balanced-vector counts in $V$ and $W$ over finite fields (`avgBalancedVectors_eq`, Corollary 3.7).
- **Section 3.3 — Nilpotent pairs over finite fields, quadruple involution, and closed enumeration**:
  - Single-space Leinster bijection and Fine–Herstein theorem $q^{n(n-1)}$ (`leinsterEndEquiv`, `natCard_isNilpotent_end`, `natCard_isNilpotent_matrix`), Gaussian $q$-binomials and rank-$r$ linear map count $\mathcal{N}_{m,n;r}$ (`natCard_linearMap_finrank_range_eq`, Lemma 3.8), rank-stratified and operator-sum nilpotent pair counts (`natCard_nilpotentPair_eq_sum_rankLinearMapCount`, Theorem 3.9; `natCard_nilpotentPair_eq_sum_pow_sub_finrank_range`, Proposition 3.10, with typographical subscript note in `## Formalization Notes`).
  - Invariant-subspace properties and disjointness of balanced and unbalanced cyclic subspaces (`NilpotentPairsAndBalance.lean`, Lemma 3.11 and Corollaries 3.12–3.14).
  - Mutually inverse quadruple bijections $\rho$ and $\rho'$ (`nonzeroBalancedQuadrupleEquivUnbalancedQuadruple`, Lemma 3.15 and Figure 3) and decomposition of balanced quadruples (`balancedQuadrupleEquivSum`, Corollary 3.16).
  - Constructive bijection $\mathrm{Hom}_K(V, W) \times \mathrm{Hom}_K(W, V) \times (V \cup_0 W) \simeq \mathcal{N}(V, W) \times V \times W$ over any field $K$, closed finite-field formula $|\mathcal{N}(V, W)| = q^{2mn - m - n}(q^m + q^n - 1)$, uniform probability $q^{-m} + q^{-n} - q^{-m-n}$ and its $n \to \infty$ limit $q^{-m} = 1/|V|$, balanced-vector probability $\frac{q^n}{q^m + q^n - 1}$, isomorphism classification of indecomposable nilpotent representations of the oriented 2-cycle quiver $\Gamma$ (Figure 1), and enumeration of balanced triples of prescribed cyclic length $\ell$ (`MainEnumeration.lean`, `IndecomposableClassification.lean`, `LengthLBalancedTriples.lean`, Theorem 3.17, Corollary 3.18, and Remarks 3.19–3.21).
- **Section 4 — Nilpotent endomorphisms over the Boolean semiring**:
  - Free $\mathbb{B}$-semimodule endomorphism equivalence, cycle-free characterization of nilpotent Boolean matrices and sharp bound $A^n = 0$ (`isNilpotent_boolMatrix_iff_no_cycle`, `pow_eq_zero_of_isNilpotent`, Lemma 4.1), bijection with labeled DAGs (`nilpotentBoolMatrixEquivDAG`, Corollary 4.2), and Robinson's signed recurrence relation for $a_n = |\mathcal{N}_n(\mathbb{B})|$ (`nilpotentBoolMatrixCount_recurrence`, Corollary 4.3, OEIS A003024).

Open research directions mentioned informally at the end of Sections 3.3 and 4 (motivic liftings of Theorem 3.17 in Remark 3.22 and counting nilpotent endomorphisms of general projective $\mathbb{B}$-semimodules associated with finite topological spaces) are expository remarks without theorem statements in the source.

## Module Overview

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_03367/EventuallyConstantPairs.lean` | §2 (`\ref{section_eventually_constant_graphs}`) | Trees, bipartite graphs, `completeBipartiteGraph` spanning-tree count $m^{n-1}n^{m-1}$, pointed spanning-tree bijection, Theorem 2.3, Corollary 2.5 |
| `Papers/arxiv_2512_03367/LinearAlgebraPairs.lean` | §3.1 (`\ref{subsection_lin_alg}`) | Lemmas 3.1–3.4 and Corollary 3.5: graph complements, composite bijectivity, two-space Fitting decomposition, ordered-basis isomorphisms |
| `Papers/arxiv_2512_03367/NilpotentPairsAndBalance.lean` | §§3.2, 3.3 (`\ref{subsection_nilp_pairs_balanced_vec}`) | Nilpotent pairs, cyclic subspaces $T[v]$, balanced/unbalanced dichotomy, Lemma 3.11, Corollaries 3.12–3.14 |
| `Papers/arxiv_2512_03367/FiniteFieldPairCounts.lean` | §3.3 (`\ref{subsection_nilp_pairs_bal_finite_field}`) | Single-space Leinster & Fine–Herstein, Gaussian $q$-binomials, Lemma 3.8, Theorem 3.9, Proposition 3.10 |
| `Papers/arxiv_2512_03367/BalancedBijection.lean` | §3.2 (`\ref{thm_gen_nilpotent_two_vs}`) | Theorem 3.6 two-space balanced-vector bijection and Corollary 3.7 equal-average theorem |
| `Papers/arxiv_2512_03367/QuadrupleInvolution.lean` | §3.3 (`\ref{lemma_quadruples}`, Fig. 3) | Lemma 3.15 quadruple bijections $\rho, \rho'$ and Corollary 3.16 balanced quadruple decomposition |
| `Papers/arxiv_2512_03367/MainEnumeration.lean` | §3.3 (`\ref{thm_dim_nilpot_pairs}`) | Theorem 3.17 wedge-union bijection and closed formula, Corollary 3.18 probability and $n \to \infty$ limit, Remark 3.19 |
| `Papers/arxiv_2512_03367/IndecomposableClassification.lean` | §3.3 (Remark 3.20, Fig. 1) | Isomorphism classification of finite-dimensional indecomposable nilpotent representations of $\Gamma$, standard models for $(m, m)$ and $(m \pm 1, m)$, $|m - n| \le 1$ |
| `Papers/arxiv_2512_03367/LengthLBalancedTriples.lean` | §3.3 (Remark 3.21) | Enumeration of balanced triples of prescribed cyclic length $\ell$ and concrete $\mathbb{F}_2$ benchmarks |
| `Papers/arxiv_2512_03367/BooleanSemiring.lean` | §4 (`\ref{section_enumeration_Bool_semiring}`) | Lemma 4.1 cycle-free nilpotency over $\mathbb{B}$, Corollary 4.2 DAG bijection, Corollary 4.3 recurrence |
| `Papers/arxiv_2512_03367.lean` | All sections | Top-level paper umbrella re-exporting all modules |

See `## Formalization Notes` for documentation of the typographical subscript discrepancy in Proposition 3.10.
