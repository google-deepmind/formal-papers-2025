# When Are Standard Graph Products Isomorphic? (`arXiv:2508.04137v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *When Are Standard Graph Products Isomorphic?* by Priti
Prasanna Mondal, M. Rajesh Kannan, and Fouzul Atik (`arXiv:2508.04137v1`). Every preliminary result,
isomorphism characterization, spectral formula, distance-regularity analysis, and boundary witness
in the preprint is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with all paper-specific declarations placed inside
`namespace Papers.arxiv_2508_04137`.

## Formalization Notes

The notes below record minor boundary-condition and typographical discrepancies identified while
formalizing *When Are Standard Graph Products Isomorphic?* by Priti Prasanna Mondal, M. Rajesh
Kannan, and Fouzul Atik (`arXiv:2508.04137v1`, submitted 2025-08-06, `main.tex`).
Every note below refers to the compiled preprint (`main.tex`) and is accompanied by
compiling Lean 4 counterexamples on finite connected simple graphs together with the corresponding
amended statements.

---

### 1. Single-Vertex (`K₁`) Boundary in Kronecker Connectivity and Cartesian–Kronecker Isomorphism

- **Compiled source locations** (`arXiv:2508.04137v1`, `main.tex`):
  - Section 2, Theorem 2.2 (lines 119–121; citing Weichsel [1962]).
  - Section 3, Theorem 3.1 (lines 221–223).
- **Note**:
  Section 3 opens with the general remark *"Let $G$ and $H$ be two simple connected graphs (with at
  least two vertices in some results)"* (line 204), and Theorems 3.4–3.8 (lines 313–356) explicitly
  include *"each with at least two vertices"*, whereas Theorem 2.2 and Theorem 3.1 omit this
  hypothesis. When single-vertex simple graphs (`K₁`, i.e. `⊤ : SimpleGraph (Fin 1)`) are allowed:
  1. In Theorem 2.2, `K₁ ⊗ C₃` is edgeless on `3` vertices and hence
     disconnected even though both `K₁` and `C₃` are connected and `C₃` contains an odd cycle;
     conversely, `K₁ ⊗ K₁` has a single vertex and is connected even though `K₁` contains no odd
     cycle; and `K₁ ⊗ P₃` has `3 ≠ 2` connected components even though both `K₁` and `P₃` are
     connected bipartite simple graphs. (Weichsel [1962, Theorem 1] assumes nontrivial connected
     factors without isolated vertices.)
  2. In Theorem 3.1, both `K₁ □ K₁` and `K₁ ⊗ K₁` are single-vertex edgeless
     graphs and are therefore isomorphic, even though `K₁` is not an odd cycle (and in the proof of
     Case I on lines 261–262, $\delta_{K_1} = 0$ satisfies $0 + 0 = 0 \cdot 0$, so minimum/maximum
     degrees do not rule out `K₁ □ K₁ ≃ K₁ ⊗ K₁`).
- **Lean counterexamples**:
  - `Papers.arxiv_2508_04137.not_connected_tensorProd_top_fin_one_cycleGraph_three`
    (`Papers/arxiv_2508_04137/Errata.lean`)
  - `Papers.arxiv_2508_04137.connected_tensorProd_top_fin_one_self_without_odd_isCycle`
    (`Papers/arxiv_2508_04137/Errata.lean`)
  - `Papers.arxiv_2508_04137.card_connectedComponent_tensorProd_top_fin_one_pathGraph_three`
    (`Papers/arxiv_2508_04137/Errata.lean`)
  - `Papers.arxiv_2508_04137.iso_boxProd_tensorProd_fin_one`
    (`Papers/arxiv_2508_04137/CartKron.lean`)
- **Amended Lean statements**:
  - Under `[Nontrivial V₁] [Nontrivial V₂]`:
    `Papers.arxiv_2508_04137.tensorProd_connected_iff_exists_odd_isCycle`,
    `Papers.arxiv_2508_04137.card_connectedComponent_tensorProd_eq_two_of_isBipartite`, and
    `Papers.arxiv_2508_04137.fintype_card_connectedComponent_tensorProd_eq_two_of_isBipartite`
    (`Papers/arxiv_2508_04137/Prelims.lean`), and
    `Papers.arxiv_2508_04137.nonempty_iso_boxProd_tensorProd_iff` /
    `Papers.arxiv_2508_04137.nonempty_iso_boxProd_tensorProd_iff_isOddCycle`
    (`Papers/arxiv_2508_04137/CartKron.lean`).
  - Unrestricted across all finite connected simple graphs (including `K₁`):
    `Papers.arxiv_2508_04137.nonempty_iso_boxProd_tensorProd_iff_unrestricted`
    (`Papers/arxiv_2508_04137/CartKron.lean`), characterizing `G □ H ≃g G.tensorProd H` by
    `(Subsingleton V ∧ Subsingleton W)` or isomorphism of both factors to `cycleGraph n` for some
    odd `n ≥ 3`.

---

### 2. Typographical Variable Mismatches (`k` vs. `s` and `ns + pt` vs. `ns + mt`) in Theorem 2.6

- **Compiled source location** (`arXiv:2508.04137v1`, `main.tex`):
  - Section 2, Theorem 2.6 (lines 160–163; citing Indulal [2009, Theorem 2.2]).
- **Note**:
  Theorem 2.6 introduces $G$ and $H$ on $m$ and $n$ vertices *"with transmission regularity $k$ and
  $t$, respectively"*, then writes $\operatorname{spec}_D(G) = \{s, \mu_2, \ldots, \mu_m\}$ (using
  $s$ in place of $k$) and states the largest distance eigenvalue of $G \Box H$ as $ns + pt$ with an
  unbound variable $p$ in place of the order $m$ of $G$. Because $D(G \Box H) = D(G) \otimes J_n +
  J_m \otimes D(H)$, the all-ones eigenvector has eigenvalue $ns + mt$; for instance, on $G = K_2$
  ($m = 2$, $s = 1$) and $H = K_3$ ($n = 3$, $t = 2$), the distance spectrum of $K_2 \Box K_3$ is
  $\{7, -3, -2, -2, 0, 0\}$, so $3 \cdot 1 + p \cdot 2 \in \operatorname{spec}_D(K_2 \Box K_3)$ holds
  for $p \in \mathbb{N}$ if and only if $p = 2 = m$.
- **Lean counterexample / witness**:
  - `Papers.arxiv_2508_04137.roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three` and
    `Papers.arxiv_2508_04137.mem_roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three_iff`
    (`Papers/arxiv_2508_04137/Errata.lean`)
- **Amended Lean statement**:
  - `Papers.arxiv_2508_04137.roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular`
    (`Papers/arxiv_2508_04137/DistanceSpectrum.lean`), proving the multiset equality with leading
    eigenvalue `|W| * s + |V| * t` (`n * s + m * t`).

---

### 3. Simple-Graph Order Threshold (`n ≥ 3` vs. `n ≥ 2`) for Cycle Adjacency Eigenvalues

- **Compiled source location** (`arXiv:2508.04137v1`, `main.tex`):
  - Section 3, Theorem 3.2 (lines 284–286; citing Bapat [2010]).
- **Note**:
  Theorem 3.2 states that for $n \ge 2$, the adjacency eigenvalues of the cycle graph $C_n$ are
  $2\cos(2\pi k / n)$ for $k = 1, \ldots, n$. Throughout the paper, all graphs are simple graphs
  (abstract, lines 59 and 83). For $n = 2$, the formula $2\cos(2\pi k / 2)$ produces $\{-2, 2\}$
  (which corresponds to a $2$-vertex multigraph with two parallel edges), whereas any $2$-vertex
  connected simple graph ($C_2 = K_2$) is $1$-regular with adjacency characteristic polynomial
  $X^2 - 1$ and spectrum $\{1, -1\}$. In Theorem 3.1 (Case III, line 270), Theorem 3.2 is only
  applied to genuine simple cycles $C_p$ ($p \ge 3$).
- **Lean counterexamples**:
  - `Papers.arxiv_2508_04137.charpoly_adjMatrix_cycleGraph_two`,
    `Papers.arxiv_2508_04137.roots_charpoly_cycleGraph_two_eq`,
    `Papers.arxiv_2508_04137.two_notMem_roots_charpoly_cycleGraph_two`, and
    `Papers.arxiv_2508_04137.roots_charpoly_cycleGraph_two_ne_cos`
    (`Papers/arxiv_2508_04137/CartKron.lean`)
- **Amended Lean statements**:
  - `Papers.arxiv_2508_04137.roots_charpoly_adjMatrix_cycleGraph` (`1`-indexed $k = 1, \ldots, n$)
    and `Papers.arxiv_2508_04137.roots_charpoly_adjMatrix_cycleGraph_zero_indexed` (`0`-indexed)
    for all `3 ≤ n` (`Papers/arxiv_2508_04137/CartKron.lean`).

---

### 4. Order Threshold (`n ≥ 2`, i.e. Odd Cycles of Length `≥ 5`) for Non-Distance-Regularity of `C_{2n+1} □ C_{2n+1}`

- **Compiled source locations** (`arXiv:2508.04137v1`, `main.tex`):
  - Section 3, inline argument following Figure 1 (line 304).
  - Section 3, Remark 3.1 (lines 306–308).
- **Note**:
  Line 304 extends the $C_5 \Box C_5$ calculation to $C_{2n+1} \Box C_{2n+1}$ without stating
  $n \ge 2$, choosing $x = (1, 1)$ and $y = (1, 3)$ and asserting $d(x, y) = 2$ and $c_2^y = 1 \ne 2 = c_2^z$;
  similarly, the penultimate sentence of Remark 3.1 (line 307) summarizes that *"when $n$ is odd,
  $C_n \otimes C_n$ forms an infinite family of non-distance-regular graphs of diameter $d$ with
  fewer than $d + 1$ distinct distance eigenvalues"* after noting $\frac{n+3}{2} < n$ for $n \ge 5$
  in the preceding sentence. When $2n + 1 = 3$ ($n = 1$ on line 304, or odd order $3$ in Remark 3.1),
  vertices $1$ and $3$ are adjacent in $C_3$, so $d((1, 1), (1, 3)) = 1 \ne 2$. In fact,
  $C_3 \Box C_3 \cong C_3 \otimes C_3$ is the $3 \times 3$ rook / Hamming graph $H(2, 3)$
  (isomorphic to the Paley graph of order $9$), which **is** distance-regular of valency $4$ and
  diameter $d = 2$ with intersection array $(4, 2; 1, 2)$ and has $\frac{3 + 3}{2} = 3 = d + 1$
  distinct distance eigenvalues $\{12, -3, 0\}$. Both non-distance-regularity and the strict
  inequality $\frac{n + 3}{2} < d + 1$ hold if and only if the odd cycle length is at least $5$.
- **Lean counterexamples**:
  - `Papers.arxiv_2508_04137.rookThreeIntersectionArray`,
    `Papers.arxiv_2508_04137.isDistanceRegular_boxProd_cycleGraph_three`, and
    `Papers.arxiv_2508_04137.isDistanceRegular_tensorProd_cycleGraph_three`
    (`Papers/arxiv_2508_04137/Errata.lean`)
- **Amended Lean statements**:
  - `Papers.arxiv_2508_04137.neighborSphereCount_boxProd_cycleGraph_odd` and
    `Papers.arxiv_2508_04137.not_isDistanceRegular_boxProd_cycleGraph_odd` for `2 ≤ n`
    (`2 * n + 1 ≥ 5`), and `Papers.arxiv_2508_04137.not_isDistanceRegular_tensorProd_cycleGraph_odd`
    and `Papers.arxiv_2508_04137.remark_iso_family` for `5 ≤ n`, `Odd n`
    (`Papers/arxiv_2508_04137/OddCycleDistance.lean`).

## Source & Attribution

- **Title**: *When Are Standard Graph Products Isomorphic?*
- **Author(s)**: Priti Prasanna Mondal, M. Rajesh Kannan, Fouzul Atik
- **Copyright**: Copyright © 2025 Priti Prasanna Mondal, M. Rajesh Kannan, Fouzul Atik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04137 (`arXiv:2508.04137v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary theorems, main characterizations, and
distance-spectral applications of `arXiv:2508.04137v1` on `SimpleGraph`:

1. **Four standard graph products**: Cartesian (`SimpleGraph.boxProd`, `G □ H`), Kronecker / direct
   (`SimpleGraph.tensorProd`), strong (`SimpleGraph.strongProd`, `G ⊠ H`), and lexicographic
   (`SimpleGraph.lexProd`).
2. **Section 2 preliminaries**:
   - Vertex degree and extremal (`minDegree` / `maxDegree`) formulas for all four products
     (Theorem 2.1).
   - Connectedness of Cartesian products (Lemma 2.1) and Weichsel's theorem
     on connectedness and bipartite component counts of Kronecker products (Theorem 2.2).
   - Diameter of Cartesian products (Theorem 2.3) and Hu–Xu's diameter formulas
     for Kronecker products of an odd cycle with bipartite graphs, paths, even cycles, and odd
     cycles (Theorem 2.4).
   - Real adjacency spectra (with algebraic multiplicities) of Cartesian and Kronecker products
     (Theorem 2.5).
   - Transmission-regular graphs (`IsTransmissionRegular`) and Indulal's Cartesian-product distance
     spectrum theorem (Theorem 2.6).
3. **Section 3 main characterizations and distance-spectral family**:
   - Complete characterization of finite connected simple graphs for which `G □ H` and
     `G.tensorProd H` are isomorphic: on vertex sets of size at least `2`, isomorphism holds if and
     only if `G` and `H` are odd cycles of equal length `n ≥ 3` (`oddCycleBoxTensorIso`,
     `nonempty_iso_boxProd_tensorProd_iff`, and `nonempty_iso_boxProd_tensorProd_iff_unrestricted`;
     Theorem 3.1).
   - Real adjacency spectrum `2 cos(2π k / n)` of cycle graphs `cycleGraph n` for `n ≥ 3`
     (Theorem 3.2).
   - Complete distance spectrum of `(cycleGraph n).tensorProd (cycleGraph n)` for odd `n ≥ 3`
     (Theorem 3.3), explicit intersection-number witnesses `c_2^y = 1 ≠ 2 = c_2^z`
     and non-distance-regularity of `C_5 □ C_5`, `C_{2n+1} □ C_{2n+1}` (`n ≥ 2`), and `C_m ⊗ C_m`
     (odd `m ≥ 5`; Section 3, line 304 and Figure 1), and the infinite family of connected,
     `4`-regular, non-distance-regular graphs `C_n ⊗ C_n` (odd `n ≥ 5`) of diameter `d = n - 1`
     with `(n + 3) / 2 < d + 1` distinct distance eigenvalues addressing Problem 4.3 of Atik and
     Panigrahi (Remark 3.1).
   - Non-isomorphism for the four remaining distinct product pairs (`G □ H` vs. `G ⊠ H`,
     `G □ H` vs. `G.lexProd H`, `G.tensorProd H` vs. `G ⊠ H`, and `G.tensorProd H` vs.
     `G.lexProd H`) and the characterization `Nonempty (G ⊠ H ≃g G.lexProd H) ↔ H = ⊤`
     (Theorems 3.4–3.8).

Minor boundary-threshold and typographical notes (`K₁` single-vertex cases, `ns + mt` in
Theorem 2.6, `n ≥ 3` for simple cycle graphs in Theorem 3.2, and `2n + 1 ≥ 5` excluding the
distance-regular `3 × 3` rook graph `C₃ □ C₃` on line 304 and Remark 3.1) are documented in
`## Formalization Notes` with compiling witnesses in `CartKron.lean` and `Errata.lean`.

## Section-to-Module Mapping

| Source section / result (`main.tex`) | Module | Key Lean declarations (`namespace Papers.arxiv_2508_04137`) |
|:--- |:--- |:--- |
| §2, Theorem 2.1 | `Papers/arxiv_2508_04137/Prelims.lean` | `degree_boxProd_pair`, `degree_tensorProd_pair`, `degree_strongProd_pair`, `degree_lexProd_pair`, `maxDegree_*_eq`, `minDegree_*_eq` |
| §2, Lemma 2.1 & Theorem 2.2 | `Papers/arxiv_2508_04137/Prelims.lean` | `boxProd_connected_iff`, `tensorProd_connected_iff_exists_odd_isCycle`, `card_connectedComponent_tensorProd_eq_two_of_isBipartite` |
| §2, Theorem 2.3 & Theorem 2.4 | `Papers/arxiv_2508_04137/Prelims.lean` | `ediam_boxProd_eq`, `diam_boxProd_eq`, `diam_cycleGraph_eq`, `diam_tensorProd_cycleGraph_of_isBipartite`, `diam_tensorProd_cycleGraph_pathGraph`, `diam_tensorProd_cycleGraph_even`, `diam_tensorProd_cycleGraph_odd` |
| §2, Theorem 2.5 | `Papers/arxiv_2508_04137/Prelims.lean` | `roots_charpoly_adjMatrix_boxProd`, `roots_charpoly_adjMatrix_tensorProd`, `exists_equiv_adjEigenvalues_boxProd`, `exists_equiv_adjEigenvalues_tensorProd` |
| §2, Theorem 2.6 & odd-cycle Fourier distance eigenbasis | `Papers/arxiv_2508_04137/DistanceSpectrum.lean` | `IsTransmissionRegular`, `distEigenvalues`, `roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular`, `cycleDistEigval`, `roots_charpoly_distanceMatrix_cycleGraph_odd` |
| §3, Theorem 3.1 & Theorem 3.2 | `Papers/arxiv_2508_04137/CartKron.lean` | `oddCycleBoxTensorIso`, `nonempty_iso_boxProd_tensorProd_iff`, `nonempty_iso_boxProd_tensorProd_iff_isOddCycle`, `nonempty_iso_boxProd_tensorProd_iff_unrestricted`, `roots_charpoly_adjMatrix_cycleGraph` |
| §3, Theorem 3.3, line 304 (Figure 1), & Remark 3.1 | `Papers/arxiv_2508_04137/OddCycleDistance.lean` | `distEigenvalues_cycleGraph_odd_one_lt_zero`, `roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd`, `neighborSphereCount_boxProd_cycleGraph_five`, `not_isDistanceRegular_boxProd_cycleGraph_odd`, `not_isDistanceRegular_tensorProd_cycleGraph_odd`, `card_toFinset_roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd`, `remark_iso_family` |
| §3, Theorems 3.4–3.8 | `Papers/arxiv_2508_04137/OtherProducts.lean` | `isEmpty_iso_boxProd_strongProd`, `isEmpty_iso_boxProd_lexProd`, `isEmpty_iso_tensorProd_strongProd`, `isEmpty_iso_tensorProd_lexProd`, `strongProdLexProdIsoOfTop`, `nonempty_iso_strongProd_lexProd_iff` |
| Boundary witnesses for `## Formalization Notes` | `Papers/arxiv_2508_04137/Errata.lean` | `not_connected_tensorProd_top_fin_one_cycleGraph_three`, `connected_tensorProd_top_fin_one_self_without_odd_isCycle`, `card_connectedComponent_tensorProd_top_fin_one_pathGraph_three`, `mem_roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three_iff`, `isDistanceRegular_boxProd_cycleGraph_three`, `isDistanceRegular_tensorProd_cycleGraph_three` |
