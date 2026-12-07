# Formalization of `arXiv:2510.25686v1` — *The Szeged Index of Power Graph of Finite Groups*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization, proved under standard Lean axioms, of
Subarsha Banerjee, *The Szeged Index of Power Graph of Finite Groups* (`arXiv:2510.25686v1`).

## Source & Attribution

- **Title**: *The Szeged Index of Power Graph of Finite Groups*
- **Author(s)**: Subarsha Banerjee (Department of Mathematics, JIS University, Kolkata, India)
- **Copyright**: Copyright © 2025 Subarsha Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25686 (`arXiv:2510.25686`, `arXiv:2510.25686v1`, submitted
  October 29, 2025); *TWMS Journal of Applied and Engineering Mathematics*, Volume: 15 Issue: 9,
  2166 - 2180, 2025 (staged TeX source: `Submission.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_25686/*.lean`) and
  companion [Formalization Notes](#formalization-notes) are an AI-generated
  mathematical formalization adapted from the source preprint `arXiv:2510.25686v1`, translating and
  formalizing the paper's definitions, theorems, propositions, proofs, and numerical benchmarks in
  Lean 4 together with statement-discrepancy repairs documented in [Formalization Notes](#formalization-notes). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Lean modules**: `Papers/arxiv_2510_25686/GeneralizedJoin.lean`,
  `Papers/arxiv_2510_25686/CyclicPowerGraph.lean`, and
  `Papers/arxiv_2510_25686/DihedralPowerGraph.lean` (all declarations under
  `namespace Papers.arxiv_2510_25686`; no root umbrella module).
- **Coverage & mathematical scope**:
  - **Sections 1–3 (Sections 2, 3.1, and 3.2)**: Every mathematical definition,
    numbered equation, theorem, and proposition is formalized inside
    `namespace Papers.arxiv_2510_25686` on canonical `SimpleGraph`, `SimpleGraph.subst`,
    `Group.powerGraph`, `Group.properPowerGraph`, `Multiplicative (ZMod n)`, and `DihedralGroup n`
    carriers. Three statement discrepancies in `arXiv:2510.25686v1` (in Theorem 2.1, Theorem 3.2,
    and Theorem 3.3) are accompanied by compiling finite counterexamples and literal-statement
    disproofs satisfying all standing assumptions of the paper alongside proved sharp repaired
    statements, and explicit domain hypotheses for Proposition 3.3 are documented alongside them
    (see [Formalization Notes](#formalization-notes)).
  - **Section 4 (SageMath scripts)**: Section 4 consists of four short SageMath
    plotting and evaluation scripts (Listings 1–4) illustrating $\mathcal{P}(\mathbb{Z}_n)$
    at $n = 21$ and $\mathcal{P}(\mathrm{D}_n)$ at $n = 10$. Rather than transcribing imperative
    plotting scripts, the exact Szeged index values computed by those scripts —
    $Sz(\mathcal{P}(\mathbb{Z}_{21})) = 510$ and $Sz(\mathcal{P}(\mathrm{D}_{10})) = 361$ — are
    formally proved in Lean (`Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_twentyOne` and
    `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_ten`).
- **Reusable mathematical foundations**:
  - `PaperLib.Combinatorics.SimpleGraph.EdgeCloseness` (`SimpleGraph.closerVertexCard`,
    `SimpleGraph.szegedIndex`)
  - `PaperLib.Combinatorics.StructuralDecomposition.Modular` (`SimpleGraph.subst`,
    `SimpleGraph.IsModularPartition`)
  - `PaperLib.Combinatorics.SimpleGraph.WienerIndex` (`SimpleGraph.wienerIndex`)
  - `PaperLib.Combinatorics.TopologicalIndex.Szeged` (`SimpleGraph.edgeSzegedWeight`,
    `SimpleGraph.IsTree.wienerIndex_eq_szegedIndex`, `SimpleGraph.szegedIndex_subst_of_nontrivial`,
    `SimpleGraph.szegedIndex_subst_top_linearOrder_of_edist_le_two`)
  - `PaperLib.GroupTheory.PowerGraph.Basic` and
    `PaperLib.GroupTheory.PowerGraph.CyclicDihedral` (`Group.powerGraph`,
    `Group.properPowerGraph`, `Nat.nontrivialDivisors`, `Nat.divisorJoinBase`,
    `Group.cyclicPowerGraphIsoSubst`, `Group.properCyclicPowerGraphIsoSubst`,
    `DihedralGroup.isMaximalInvolution_sr`, `DihedralGroup.powerGraphRotationsIso`)

## Mathematical Overview

1. **Wiener Index, Szeged Index & Generalized Joins (`GeneralizedJoin.lean`)**:
   - Establishes the rational Wiener index identity $W(G) = \frac{1}{2}\sum_{a,b \in V(G)} d(a,b)$,
     shortest-path closer-count formulas $n_1(ab \mid G)$ and $n_2(ab \mid G)$ on finite connected
     graphs, and the Wiener–Gutman coincidence $W(G) = Sz(G)$ on finite trees.
   - Models the $\mathcal{G}$-join $\mathcal{G}[G_1, \dots, G_n]$ via Gallai graph substitution
     `calG.subst G : SimpleGraph (Σ i : Fin n, V i)`. Proves both the general formula for
     $Sz(\mathcal{G}[G_1, \dots, G_n])$ over any finite connected base $\mathcal{G}$ and arbitrary
     nonempty finite fibers $G_i$ (`Papers.arxiv_2510_25686.szegedIndex_subst_fin_of_connected`)
     and Theorem 2.1's exact ordered-edge formula when every $G_i$ is complete and
     $\mathrm{diam}(\mathcal{G}) \le 2$
     (`Papers.arxiv_2510_25686.szegedIndex_subst_fin_eq_paper_formula`), together with
     counterexamples $P_4[K_1, K_1, K_1, K_1]$ (`10 ≠ 8`) and $K_2[P_3, K_1]$ (`9 ≠ 7`), universal
     disproof `Papers.arxiv_2510_25686.not_forall_szegedIndex_subst_fin_eq_paper_formula`, and
     witness $P_3[K_1, K_2, K_3]$ (`24`).
2. **Power Graphs of Finite Cyclic Groups $\mathbb{Z}_n$ (`CyclicPowerGraph.lean`)**:
   - Formalizes the positive-exponent adjacency equivalence
     (`Papers.arxiv_2510_25686.powerGraph_adj_iff_exists_pos_pow`), prime-factorization divisor
     counts (`Papers.arxiv_2510_25686.card_nontrivialDivisors_eq_prod_orderEmbOfFin`), the
     Mehranian–Gholami–Ashrafi clique-join decomposition $\mathcal{P}(\mathbb{Z}_n) \cong
     \mathcal{G}[K_\ell, K_{\varphi(d_1)}, \dots, K_{\varphi(d_D)}]$
     (`Group.cyclicPowerGraphIsoSubst`, `Papers.arxiv_2510_25686.cyclicPowerGraphIsoSubst_spec`),
     and the closed-form Szeged index formulas for $\mathcal{P}(\mathbb{Z}_n)$ and
     $\mathcal{P}(\mathbb{Z}_n^*)$ for all $n \ge 2$
     (`Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod`,
     `Papers.arxiv_2510_25686.szegedIndex_properPowerGraph_zmod`, and arbitrary finite cyclic
     group transfers).
   - Proves the exact closed-form specializations for prime powers $n = p^m$
     (`Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_prime_pow`), products of distinct
     primes $n = p q$ over `ℕ` and `ℚ`
     (`Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_mul_primes`,
     `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_mul_primes_cast_rat`), and $n = p q^2$
     over `ℤ` (`Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_prime_mul_prime_sq`), the
     divisibility-antichain characterization and $n = 8$ counterexample (`28 ≠ 48`), and exact
     evaluations at $n \in \{6, 8, 12, 18, 21\}$.
3. **Power Graphs of Dihedral Groups $\mathrm{D}_n$ (`DihedralPowerGraph.lean`)**:
   - Formalizes the generator-and-relation presentation and universal homomorphism property of
     `DihedralGroup n` (`Papers.arxiv_2510_25686.dihedral_presentation_spec`,
     `Papers.arxiv_2510_25686.dihedral_existsUnique_monoidHom_of_relations`), the decomposition
     of $E(\mathcal{P}(\mathrm{D}_n))$ into non-identity rotation edges, identity-to-rotation edges,
     and $n$ pendant reflection edges, and Theorem 3.3 relating $Sz(\mathcal{P}(\mathrm{D}_n))$ to
     $Sz(\mathcal{P}(\mathbb{Z}_n^*))$ for all $n \ge 2$
     (`Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral`).
   - Proves Proposition 3.4 for $n = p q$ over `ℕ` and `ℤ`
     (`Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_mul_primes`,
     `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_mul_primes_cast_int`), the $n = 8$
     counterexample (`204 ≠ 206`) separating undirected divisor comparability from directed
     divisibility, and exact evaluations at $n = 6$ (`121`) and $n = 10$ (`361`).

## Source-to-Lean Mapping

| Paper Section & Item (`Submission.tex`, `arXiv:2510.25686v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Eqs. (1)–(4) (lines 89–114) & power-graph def (lines 128, 295) | `GeneralizedJoin.lean`, `CyclicPowerGraph.lean` | `Papers.arxiv_2510_25686.wienerIndex_cast_rat`, `Papers.arxiv_2510_25686.closerVertexCard_pair_eq_card_filter_dist`, `Papers.arxiv_2510_25686.isTree_wienerIndex_eq_sum_edgeFinset_closerVertexCard_mul`, `Papers.arxiv_2510_25686.szegedIndex_eq_sum_edgeFinset_card_filter_dist`, `Papers.arxiv_2510_25686.powerGraph_adj_iff_exists_pos_pow` |
| Sec. 2, Def. 2.1 (lines 147–153) | `GeneralizedJoin.lean` | `SimpleGraph.subst` (`calG.subst G`) |
| Sec. 2, Thm. 2.1 (lines 156–287) | `GeneralizedJoin.lean` | `Papers.arxiv_2510_25686.szegedIndex_subst_fin_eq_paper_formula`, `Papers.arxiv_2510_25686.szegedIndex_subst_fin_of_connected`, `Papers.arxiv_2510_25686.szegedIndex_subst_fin_one`, `Papers.arxiv_2510_25686.pathGraph_four_subst_counterexample`, `Papers.arxiv_2510_25686.fanJoin_subst_counterexample`, `Papers.arxiv_2510_25686.not_forall_szegedIndex_subst_fin_eq_paper_formula` |
| Sec. 3.1, Eq. (11) (lines 319–321) | `CyclicPowerGraph.lean` | `Papers.arxiv_2510_25686.card_divisors_eq_prod_orderEmbOfFin`, `Papers.arxiv_2510_25686.card_nontrivialDivisors_eq_prod_orderEmbOfFin` |
| Sec. 3.1, Thm. 3.1 (lines 336–340) | `CyclicPowerGraph.lean` | `Group.cyclicPowerGraphIsoSubst`, `Papers.arxiv_2510_25686.cyclicPowerGraphIsoSubst_spec` |
| Sec. 3.1, Thm. 3.2 (lines 346–417) | `CyclicPowerGraph.lean` | `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_isCyclic`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_eq_paperStmtFormula_iff`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_eight_ne_paperStmtFormula`, `Papers.arxiv_2510_25686.not_forall_szegedIndex_powerGraph_zmod_eq_paperStmtFormula` |
| Sec. 3.1, Prop. 3.1 (lines 419–426) | `CyclicPowerGraph.lean` | `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_prime_pow` |
| Sec. 3.1, Prop. 3.2 (lines 427–470) | `CyclicPowerGraph.lean` | `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_mul_primes`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_mul_primes_cast_rat` |
| Sec. 3.1, Prop. 3.3 (lines 472–567) | `CyclicPowerGraph.lean` | `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_prime_mul_prime_sq` |
| Sec. 3.2, Def. 3.1 (lines 575–581) | `DihedralPowerGraph.lean` | `Papers.arxiv_2510_25686.dihedral_presentation_spec`, `Papers.arxiv_2510_25686.dihedral_existsUnique_monoidHom_of_relations`, `Papers.arxiv_2510_25686.dihedral_closure_r_one_sr_zero` |
| Sec. 3.2, Thm. 3.3 (lines 627–759) | `DihedralPowerGraph.lean` | `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_eq_directedDivFormula_iff`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_eight_ne_directedDivFormula`, `Papers.arxiv_2510_25686.not_forall_szegedIndex_powerGraph_dihedral_eq_directedDivFormula` |
| Sec. 3.2, Prop. 3.4 (lines 762–789) | `DihedralPowerGraph.lean` | `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_mul_primes`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_mul_primes_cast_int` |
| Sec. 3.2, Fig. 3 ($n = 6$) & Sec. 4, Listings 2 & 4 ($n = 21, 10$) | `CyclicPowerGraph.lean`, `DihedralPowerGraph.lean` | `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_six`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_twentyOne`, `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_ten` |

## Formalization Notes

This section records three statement discrepancies and one explicit domain-hypothesis
clarification encountered while formalizing Subarsha Banerjee,
*The Szeged Index of Power Graph of Finite Groups*, `arXiv:2510.25686v1`
(`Submission.tex`). Each item cites the exact compiled location in
`arXiv:2510.25686v1`, explains the mathematical discrepancy or implicit domain condition under the
paper's standing assumptions, provides compiling Lean 4 counterexamples and literal-statement
disproofs (where applicable) proved under standard Lean axioms alongside standing-hypothesis
non-vacuity witnesses, and points to the proved repaired statements.

---

### 1. Theorem 2.1 (`Submission.tex`, lines 156–166) — Complete-Fiber and Diameter-`≤ 2` Hypotheses in the Generalized-Join Formula

- **Compiled source location (`arXiv:2510.25686v1`)**: Section 2, Theorem 2.1
  (lines 156–166) and proof steps on lines 199–205 and 247–258.
- **Statement in paper**: For a finite simple connected base graph $\mathcal{G}$ on $\{1, \dots, n\}$
  and disjoint connected graphs $G_1, \dots, G_n$ of orders $n_1, \dots, n_n$, Theorem 2.1 states
  \[
    Sz(\mathcal{G}[G_1, \dots, G_n]) = \sum_{i=1}^n Sz(G_i) +
      \sum_{\substack{i,j=1 \\ i < j,\, i \sim j}}^n
      \left(\sum_{\substack{k=1 \\ k \sim i,\, k \nsim j}}^n |G_k| + 1\right)
      \left(\sum_{\substack{k=1 \\ k \nsim i,\, k \sim j}}^n |G_k| + 1\right) |G_i|\,|G_j|
  \]
  (with $k \nsim j$ denoting distinct non-adjacent base vertices, i.e. $k \in V(\mathcal{G})
  \setminus \{j\}$ and $k \nsim_{\mathcal{G}} j$).
- **Mathematical discrepancy**: Two tacit structural hypotheses — both of which hold automatically in
  every power-graph application in Section 3, where $\mathcal{G}$ has a dominating vertex and every
  constituent graph is complete — are omitted from Theorem 2.1:
  1. *Extended diameter at most $2$ on $\mathcal{G}$*: On line 250, for an inter-fiber edge between
     $a \in V(G_i)$ and $b \in V(G_j)$ ($i \sim_{\mathcal{G}} j$), the proof concludes that any
     external vertex $x \in V(G_k)$ ($k \notin \{i, j\}$) satisfying $d_G(x, a) < d_G(x, b)$ must
     have $k \sim_{\mathcal{G}} i$ and $k \nsim_{\mathcal{G}} j$. In general, $d_G(x, a) =
     d_{\mathcal{G}}(k, i)$ and $d_G(x, b) = d_{\mathcal{G}}(k, j)$, so fibers with $2 \le
     d_{\mathcal{G}}(k, i) < d_{\mathcal{G}}(k, j)$ also contribute whenever
     $\mathrm{diam}(\mathcal{G}) > 2$.
  2. *Completeness of the constituent graphs $G_i$*: When $i$ has a neighbor in $\mathcal{G}$, two
     distinct non-adjacent vertices of $G_i$ lie at distance $2$ in $G = \mathcal{G}[G_1, \dots,
     G_n]$. Consequently, for an inter-fiber edge $ab$ ($a \in G_i$, $b \in G_j$, $i \sim j$), the
     $|G_j| - 1 - \deg_{G_j}(b)$ vertices of $G_j$ non-adjacent to $b$ lie at distance $1$ from $a$
     and distance $2$ from $b$, contributing to $n_1(ab \mid G)$; moreover, intra-fiber distances
     exceeding $2$ in $G_i$ are truncated to $2$ in $G$.
- **Compiling counterexamples and non-vacuity witness (`Papers/arxiv_2510_25686/GeneralizedJoin.lean`)**:
  - `Papers.arxiv_2510_25686.pathGraph_four_subst_counterexample`: $\mathcal{G} = P_4$
    (`pathGraph 4` on `Fin 4`, connected) and $G_i = K_1$ (`⊤ : SimpleGraph (Fin 1)`, connected of
    order $1$), so $G = P_4[K_1, K_1, K_1, K_1] \cong P_4$ is connected with $Sz(G) = 10$, whereas
    the displayed formula (`Papers.arxiv_2510_25686.generalizedJoinPaperFormula`) evaluates to $8$.
  - `Papers.arxiv_2510_25686.fanJoin_subst_counterexample`: $\mathcal{G} = K_2$
    (`⊤ : SimpleGraph (Fin 2)`, connected of diameter $1$), $G_0 = P_3$ (`pathGraph 3`, connected
    of order $3$), and $G_1 = K_1$ (`⊤ : SimpleGraph (Fin 1)`, connected of order $1$), so
    $G = K_2[P_3, K_1]$ is connected with $Sz(G) = 9$, whereas the displayed formula evaluates to $7$.
  - `Papers.arxiv_2510_25686.not_forall_szegedIndex_subst_fin_eq_paper_formula`: disproves the
    unguarded universal statement across finite connected base and constituent graphs.
  - `Papers.arxiv_2510_25686.p3Join_standing_hypotheses_nonvacuous`: exhibits $P_3[K_1, K_2, K_3]$
    satisfying all standing and repaired hypotheses with Szeged index $24$.
- **Proved repaired statements (`Papers/arxiv_2510_25686/GeneralizedJoin.lean`)**:
  - `Papers.arxiv_2510_25686.szegedIndex_subst_fin_eq_paper_formula`: proves Theorem 2.1's exact
    displayed formula under `(hcomplete : ∀ i, G i = ⊤)` and `(hdiam : ∀ i j, calG.edist i j ≤ 2)`.
  - `Papers.arxiv_2510_25686.szegedIndex_subst_fin_of_connected` and
    `Papers.arxiv_2510_25686.szegedIndex_subst_fin_one`: prove the general Szeged index formula
    for $\mathcal{G}[G_1, \dots, G_n]$ over an arbitrary finite connected base graph $\mathcal{G}$
    and arbitrary nonempty finite constituent graphs $G_i$ without completeness or diameter
    restrictions.

---

### 2. Theorem 3.2 (`Submission.tex`, line 351 vs. proof lines 388–409) — Third Summand in the Formula for $Sz(\mathcal{P}(\mathbb{Z}_n))$

- **Compiled source location (`arXiv:2510.25686v1`)**: Section 3.1, Theorem 3.2
  (displayed statement on lines 350–354 vs. proof Eq. (13) on line 392 and
  lines 401, 409; note also a minor upper-index typo `n` for `D` on lines 410–413).
- **Statement vs. proof in paper**: In the proof of Theorem 3.2 (lines 392, 401, and 409) — and
  again when invoking Theorem 3.2 in Eq. (14) of Proposition 3.3 (line 514) — the
  contribution of edges between the dominating clique $S$ (of size $\ell = \varphi(n) + 1$) and the
  proper-divisor cliques $K_{\varphi(d_i)}$ is derived as
  \[
    \sum_{i=1}^D \left(\sum_{\substack{k=1 \\ d_k \nsim d_i}}^D \varphi(d_k) + 1\right) \ell \,
    \varphi(d_i).
  \]
  In the displayed statement of Theorem 3.2 on line 351, however, the inner factor is written as
  $(n - \ell - \varphi(d_i) + 1)\varphi(d_i)\ell$. Because $\sum_{k=1}^D \varphi(d_k) = n - \ell$,
  the expression $n - \ell - \varphi(d_i)$ sums $\varphi(d_k)$ over all $k \neq i$, omitting the
  subtraction of $\sum_{k \neq i,\, d_k \sim d_i} \varphi(d_k)$ whenever $d_i$ is comparable under
  divisibility to another nontrivial proper divisor $d_k$.
- **Compiling counterexample and non-vacuity witness (`Papers/arxiv_2510_25686/CyclicPowerGraph.lean`)**:
  - `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_eight_ne_paperStmtFormula` and
    `Papers.arxiv_2510_25686.not_forall_szegedIndex_powerGraph_zmod_eq_paperStmtFormula`: for
    $n = 8 > 2$ (nontrivial proper divisors $d_1 = 2$ and $d_2 = 4$ with $2 \mid 4$),
    `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_eight` proves
    $Sz(\mathcal{P}(\mathbb{Z}_8)) = \binom{8}{2} = 28$ (matching Proposition 3.1 and the proof's
    formula), whereas `Papers.arxiv_2510_25686.cyclicPowerPaperStmtFormula_eight` shows that the
    line-351 expression evaluates to $48$.
  - `Papers.arxiv_2510_25686.cyclicPowerGraph_standing_hypotheses_nonvacuous`: witnesses $n = 12 > 2$
    with $D = 4$ nontrivial proper divisors and $Sz(\mathcal{P}(\mathbb{Z}_{12})) = 180$.
- **Proved repaired statements (`Papers/arxiv_2510_25686/CyclicPowerGraph.lean`)**:
  - `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod` and
    `Papers.arxiv_2510_25686.szegedIndex_powerGraph_isCyclic`: prove the exact proof formula for
    all $n \ge 2$ (generalizing $n > 2$).
  - `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_eq_paperStmtFormula_iff`: proves that
    line 351's displayed expression agrees with $Sz(\mathcal{P}(\mathbb{Z}_n))$ if and only if no
    two distinct nontrivial proper divisors of $n$ divide one another (which holds in particular for
    primes, squares of primes, and products of two distinct primes).

---

### 3. Theorem 3.3 (`Submission.tex`, line 636) — Symmetric vs. Directed Divisibility Adjacency on Nontrivial Proper Divisors

- **Compiled source location (`arXiv:2510.25686v1`)**: Section 3.2, Theorem 3.3
  (line 636; see also proof step Eq. (21) on line 717, which
  omits the Case 1 term $(n + 1)\varphi(n)$ before restoring it on line 753).
- **Statement in paper**: Theorem 3.3 expresses $Sz(\mathcal{P}(\mathrm{D}_n))$ using the inner sum
  $\sum_{k=1,\, d_k \nsim d_i}^D \varphi(d_k)$ as both $i$ and $k$ range independently over
  $\{1, \dots, D\}$, followed on line 636 by the annotation "$d_k \sim d_i$ only when $d_k \mid
  d_i$."
- **Mathematical discrepancy**: In Section 3.1 (line 324), $d_1 < \dots < d_D$ are listed in
  increasing order, so for $k < i$ the undirected adjacency relation in $\mathcal{G}$ reduces to
  $d_k \mid d_i$. In Theorem 3.3, however, $k$ ranges over all indices above and below $i$: an
  element of order $d_k$ is adjacent in $\mathcal{P}(\mathbb{Z}_n)$ to an element of order $d_i$
  ($k \neq i$) whenever $d_k \mid d_i$ *or* $d_i \mid d_k$. Reading "$d_k \sim d_i$ only when
  $d_k \mid d_i$" literally as a directed divisibility condition includes multiples $d_k$ of $d_i$
  ($d_i \mid d_k$, $d_k \nmid d_i$) among the non-neighbors of $d_i$.
- **Compiling counterexample and non-vacuity witness (`Papers/arxiv_2510_25686/DihedralPowerGraph.lean`)**:
  - `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_eight_ne_directedDivFormula` and
    `Papers.arxiv_2510_25686.not_forall_szegedIndex_powerGraph_dihedral_eq_directedDivFormula`:
    at $n = 8 > 2$ ($d_1 = 2$, $d_2 = 4$),
    `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_eight` proves
    $Sz(\mathcal{P}(\mathrm{D}_8)) = 204$, whereas
    `Papers.arxiv_2510_25686.dihedralPowerDirectedDivFormula_eight` (and
    `Papers.arxiv_2510_25686.dihedralPowerDirectedDivFormula_eq_no_ne`) shows that the literal
    directed reading evaluates to $206$ because $4 \nmid 2$.
  - `Papers.arxiv_2510_25686.dihedralPowerGraph_standing_hypotheses_nonvacuous`: witnesses
    $n = 6 > 2$ with $Sz(\mathcal{P}(\mathrm{D}_6)) = 121$.
- **Proved repaired statements (`Papers/arxiv_2510_25686/DihedralPowerGraph.lean`)**:
  - `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral`: proves Theorem 3.3 for all
    $n \ge 2$ using the symmetric undirected divisor-graph relation
    `((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ` (neither $d_k \mid d_i$ nor $d_i \mid d_k$).
  - `Papers.arxiv_2510_25686.szegedIndex_powerGraph_dihedral_eq_directedDivFormula_iff`: proves
    that the directed formula coincides with $Sz(\mathcal{P}(\mathrm{D}_n))$ if and only if
    `n.nontrivialDivisors` is a divisibility antichain.

---

### 4. Proposition 3.3 (`Submission.tex`, lines 472–486) — Explicit Distinct-Primes Hypotheses and Domain Generalizations

- **Compiled source location (`arXiv:2510.25686v1`)**: Section 3.1, Proposition 3.3 (lines 472–480;
  proof lines 483–486); see also Proposition 3.2 (lines 427–432) and Proposition 3.4
  (lines 762–768).
- **Implicit domain hypotheses in Proposition 3.3**: Continuing immediately from Proposition 3.2,
  the statement of Proposition 3.3 on line 472 writes "If $n = pq^2$" without repeating that
  $p$ and $q$ are distinct primes. Its proof (lines 484–486) explicitly uses the four distinct
  positive proper divisors $\{p, q, q^2, pq\}$ ($D = 4$) and the multiplicative totient identity
  $\varphi(pq^2) = q(p - 1)(q - 1)$, both of which presuppose that $p$ and $q$ are primes with
  $p \neq q$ (for example, at $p = q = 2$ one has $n = 8$ and $Sz(\mathcal{P}(\mathbb{Z}_8)) = 28$,
  whereas the displayed expression evaluates to $99$). Accordingly,
  `Papers.arxiv_2510_25686.szegedIndex_powerGraph_zmod_prime_mul_prime_sq` (`CyclicPowerGraph.lean`)
  states the explicit hypotheses `(hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)` and casts the
  identity to `ℤ` so the alternating degree-6 polynomial requires no truncated `ℕ`-subtraction
  guards.
- **Strict domain generalizations**: Propositions 3.2 and 3.4 are formalized symmetrically for all
  distinct primes `p ≠ q` (strictly generalizing `p < q` in `Submission.tex`, lines 428 and 763),
  and Theorems 3.2 and 3.3 are formalized for all `n ≥ 2` (strictly generalizing `n > 2` in
  `Submission.tex`, lines 348 and 629).
