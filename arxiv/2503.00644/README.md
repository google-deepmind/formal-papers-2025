# On the Ramsey–Turán Problem for 4-Cliques (`arXiv:2503.00644`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Béla Csaba's Regularity-lemma-free proof of an essentially tight,
single-exponential quantitative bound for the $K_4$ Ramsey–Turán problem. Every compiled definition,
intermediate claim, lemma, observation, corollary, and theorem of `arXiv:2503.00644` is formalized
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero unproved conjecture or preprint hypotheses.

## Formalization Notes

Formalization notes for Béla Csaba, *"On the Ramsey–Turán Problem for 4-Cliques"*,
`arXiv:2503.00644` (`main.tex`, lines 1–732; DOI:
`https://doi.org/10.1137/23m1619794`).

### 1. Low-Degree Induced Edge Bound in Step 5 (Claim 3.15, `main.tex` lines 623–632)

#### Source Statement and Proof Sketch

In Section 3, Step 5 (`main.tex`, lines 552–586), a bipartition $(A, B)$ of a $K_4$-free $n$-vertex
graph $G$ is partitioned on side $A$ (and symmetrically on $B$) into

- $I_A = \{v \in A : \deg_G(v, B) > |B|/2 + 4\alpha(G)\}$,
- $L_A = \{v \in A : (|B| + \alpha(G))/2 < \deg_G(v, B) \le |B|/2 + 4\alpha(G)\}$,
- $M_A = \{v \in A : \deg_G(v, B) \le (|B| + \alpha(G))/2\}$.

The modified graph $G'$ (`csabaModifiedGraph G A B`) is formed from $G$ by deleting all internal
edges in $G[A]$ incident to $L_A$ (and in $G[B]$ incident to $L_B$) and adding all missing cross
edges between $I_A \cup L_A$ and $B$ (and between $I_B \cup L_B$ and $A$). Claim 3.15
(lines 623–625) states

$$e(G'[M_A]) \le \bigl(\alpha(G) - (|I_A| + |L_A|)\bigr)^2 \quad \text{and} \quad e(G'[M_B]) \le \bigl(\alpha(G) - (|I_B| + |L_B|)\bigr)^2.$$

The proof (lines 627–632) notes that $I_A \cup L_A$ is independent in $G'[A]$ and satisfies
$e(G'[M_A, I_A \cup L_A]) = 0$, concluding that a maximum independent set of $G'[M_A]$ has size at
most $\alpha(G) - |I_A| - |L_A|$, and then applies Lemma 3.12 ($e(F) \le \alpha(F)^2$
for $\{C_3, C_5, C_7\}$-free graphs $F$).

#### Note

Deleting all edges between $L_A$ and $M_A$ when passing from $G$ to $G'$ makes the union of
$I_A \cup L_A$ with an independent set $J \subseteq M_A$ independent in $G'$, so its cardinality is
bounded by $\alpha(G')$ rather than $\alpha(G)$. Because $G'$ deletes edges of $G[A]$ between $L_A$
and $M_A$ while only adding cross-edges between $A$ and $B$, $\alpha(G'[A])$ (and $\alpha(G')$) can
strictly exceed $\alpha(G)$. By contrast, vertices of $I_A$ already have $\deg_G(v, A) = 0$ in the
original graph $G$ (Claim 3.13), so $I_A \cup J$ is genuinely independent in $G$ itself and
has size at most $\alpha(G)$.

#### Formalized Counterexample on `Fin 20`

In `Papers/arxiv_2503_00644/EdgeBound.lean`, `Papers.arxiv_2503_00644.claim315CounterexampleGraph`
constructs an explicit $20$-vertex graph $G$ with balanced bipartition
$(A, B) = (\{0, \dots, 9\}, \{10, \dots, 19\})$ (`claim315CounterexamplePartA`,
`claim315CounterexamplePartB`):

- $A$ is partitioned into $L_A = \{0, 1, 2, 3, 4\}$ (independent) and $M_A = \{5, 6, 7, 8, 9\}$
  (with $I_A = \emptyset$), with matching edges $\{0,5\}, \{1,6\}, \{2,7\}, \{3,8\}, \{4,9\}$
  between $L_A$ and $M_A$, the $4$-cycle $6 - 7 - 8 - 9 - 6$ on $\{6, 7, 8, 9\}$, and vertex $5$
  internally isolated inside $M_A$, so $G[A]$ is bipartite (hence free of all odd cycles, in
  particular $C_3$, $C_5$, and $C_7$) and $e(G'[M_A]) = e(G[M_A]) = 4$.
- $B$ induces the $5$-edge perfect matching $\{\{10, 11\}, \{12, 13\}, \{14, 15\}, \{16, 17\},
  \{18, 19\}\}$, so $G[B]$ is bipartite with $1$-regular internal degrees (and $I_B = L_B =
  \emptyset$, $M_B = B$).
- Cross-edges join each $u \in L_A = \{0, \dots, 4\}$ to $B \setminus \{10 + 2u, 11 + 2u\}$
  ($\deg_G(u, B) = 8$), join each $u \in M_A = \{5, \dots, 9\}$ to the matched pair
  $\{10 + 2(u - 5), 11 + 2(u - 5)\}$, and additionally join vertex $5$ to $\{12, 14\}$
  (giving $\deg_G(5, B) = 4$ and $\deg_G(u, B) = 2$ for $u \in \{6, 7, 8, 9\}$).

Relaxing only the Step 1–3 asymptotic parameter regime ($n \ge \sqrt{N}$,
$\alpha(G)/n \le \sqrt{2\gamma}$) so that a concrete small-order graph can be checked exhaustively,
the theorem `Papers.arxiv_2503_00644.claim315Counterexample_disproof` verifies under standard Lean
axioms that $(G, A, B)$ on `Fin 20` satisfies all Step 4–5 structural hypotheses invoked in Step 5:

- `IsBipartition A B` with $|A| = |B| = 10$ and $\alpha(G) = 5$
  (`indepNum_claim315CounterexampleGraph`);
- $G$ is $K_4$-free with $\delta(G) \ge 5 = n / 4$, internal degrees $\deg_G(v, A) \le 5$ and
  $\deg_G(u, B) \le 5$, balanced part sizes $|A|, |B| \ge n/2 - 3\alpha(G)$, and both $G[A]$ and
  $G[B]$ free of $C_3$, $C_5$, and $C_7$;
- $G'$ satisfies $e(G) \le e(G')$ and remains $K_4$-free;
- yet $|I_A| = 0$ and $|L_A| = 5$, so $(\alpha(G) - (|I_A| + |L_A|))^2 = (5 - 5)^2 = 0$, whereas
  $e(G'[M_A]) = 4 > 0$.

#### Formalized Repairs and Impact on Theorem 1.3

Both natural repairs of Claim 3.15 hold and are formalized in `EdgeBound.lean` (and
specialized to `(csabaPartA G, csabaPartB G)` in `RamseyTuranBound.lean`):

1. **Modified-graph independence repair**
   (`Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_modified_indepNum_sq`):
   replacing $\alpha(G)$ with $\alpha(G')$ yields
   $$e(G'[M_A]) \le \bigl(\alpha(G') - (|I_A| + |L_A|)\bigr)^2.$$
2. **Original-graph high-degree subtraction repair**
   (`Papers.arxiv_2503_00644.card_edgeFinset_induce_csabaLowDegPart_le_sub_highDeg_sq`):
   since every $v \in I_A$ satisfies $\deg_G(v, A) = 0$, combining $I_A$ with an independent set of
   $G[M_A] = G'[M_A]$ stays independent in $G$, giving
   $$e(G'[M_A]) = e(G[M_A]) \le \bigl(\alpha(G) - |I_A|\bigr)^2.$$

The Step 5 concluding bound (Theorem 1.3, lines 638–656) is completely unaffected: bounding
$e(G, A, B) + 2 e(G[A])$ directly on $G$ via the second repair, $\deg_G(v, B) \le |B|/2 + 4\alpha(G)$
for $v \in L_A$, and $\deg_G(v, M_A) \le \alpha(G)$ for $v \in L_A$ gains $|L_A|(|B|/2 - 6\alpha(G))$
over the $G'$ cross-edge bound $|L_A|\cdot |B|$, which dominates the quadratic difference
$2(\alpha(G) - |I_A|)^2 - 2(\alpha(G) - |I_A| - |L_A|)^2 \le 4\alpha(G)|L_A|$ whenever
$|B| \ge 20\alpha(G)$ (here $|B| \ge n/2 - 3\alpha(G) \ge 20\alpha(G)$). Consequently, the exact
auxiliary function $f_A(x) = x(b + \alpha(G))/2 + (a - x)b + 2(\alpha(G) - (a - x))^2$ from lines
643–654 still upper-bounds the edges incident to $A$ and $B$, yielding the unchanged main theorem
`Papers.arxiv_2503_00644.csaba_k4_ramsey_turan` (Theorem 1.3).

## Source & Attribution

- **Title**: *On the Ramsey–Turán Problem for 4-Cliques*
- **Author(s)**: Béla Csaba
- **Copyright**: Copyright © 2025 Béla Csaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00644 (`arXiv:2503.00644v1`); DOI: https://doi.org/10.1137/23m1619794; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2503.00644` (`main.tex`, lines
  1–732 up to `\end{document}`).
- **Canonical carriers**: Graphs, cliques, independent sets, independence numbers, induced
  subgraphs, edge densities, bipartitions, and Ramsey–Turán numbers/densities are stated on
  `SimpleGraph V`, `SimpleGraph.CliqueFree`, `SimpleGraph.indepNum`, `SimpleGraph.IsContained`
  (`⊑`), `SimpleGraph.edgeDensity`, `SimpleGraph.IsBipartition`, `SimpleGraph.ramseyTuranNumber`,
  `SimpleGraph.subgraphRamseyTuranNumber`, and `SimpleGraph.ramseyTuranDensity`.
- **Source statement discrepancy**: Claim 3.15 (`main.tex` lines 623–632)
  overstates the low-degree induced edge bound in the modified graph $G'$ by using $\alpha(G)$ in
  place of $\alpha(G')$ after deleting edges between $L_A$ and $M_A$. An explicit $20$-vertex
  counterexample (`claim315CounterexampleGraph`, `claim315Counterexample_disproof`) and two sharp
  repairs are formalized in `EdgeBound.lean` without affecting the Step 5 final edge bound or the
  main theorem; see `## Formalization Notes`.

## Module Map

### Reusable Extremal Graph Theory Leaf (`PaperLib/`)

- `PaperLib/Combinatorics/ExtremalGraphTheory/RamseyTuran.lean`:
  - General-$H$ subgraph Ramsey–Turán number `SimpleGraph.subgraphRamseyTuranNumber` (Sós 1969) and
    exact bridge `SimpleGraph.subgraphRamseyTuranNumber_completeGraph_succ` to
    `SimpleGraph.ramseyTuranNumber`.
  - Odd-cycle-free edge upper bound `SimpleGraph.IsC3C5Free.card_edgeFinset_le_indepNum_sq` and
    `SimpleGraph.card_edgeFinset_le_indepNum_sq_of_free_c3_c5_c7` ($e(F) \le \alpha(F)^2$ for
    $\{C_3, C_5, C_7\}$-free graphs, Lemma 3.12).
  - Asymmetric lower-regularity predicate `SimpleGraph.IsLowerRegularPair` ($\varepsilon^+$-regular
    pairs) and uniform-subset edge-density averaging `SimpleGraph.edgeDensity_eq_avg_powersetCard` /
    `SimpleGraph.exists_powersetCard_edgeDensity_le` (Claim 2.4).

### Paper Formalization (`Papers/arxiv_2503_00644/` and `Papers/arxiv_2503_00644.lean`)

All paper-specific declarations reside inside `namespace Papers.arxiv_2503_00644`:

- `Papers/arxiv_2503_00644/MinDegree.lean`:
  - Single-exponential constants `csabaNu` ($\nu = 1/500$), `csabaGamma`
    ($\gamma = \exp(-10\log(1/\nu)/\nu)$), and `csabaN` ($N = \exp(10\log(1/\nu)/\nu)$), together
    with exponential-polynomial comparison bounds (Fact 3.2).
  - Neighborhood degree-sum inequality `degreeIn_add_degreeIn_le_card_add_indepNum` (Observation 3.1).
  - Minimal dense subset `minDenseSubset` and induced subgraph `minDenseSubgraph`, proving
    $|V_1| > \sqrt{\alpha(G)n/2} \ge \sqrt{\alpha(G)N/2}$ (Claim 2.1) and minimum degree
    $\delta(G_1) \ge |V_1|/4$ (Claim 2.2).
- `Papers/arxiv_2503_00644/QuasiRandomPair.lean`:
  - Iterative peeling degree bound `degreeIn_sdiff_le_two_mul_sum_of_peeling` (Claim 2.6).
  - Asymmetric $\varepsilon^+$-regular pair extraction `exists_isLowerRegularPair_of_degreeIn_ge`
    and `exists_disjoint_isLowerRegularPair_of_degreeIn_ge` (Lemma 2.5).
- `Papers/arxiv_2503_00644/PartitionCore.lean`:
  - Steps 1–4 decomposition sets (`csabaB0`, `csabaA0`, `csabaB1`, `csabaA1`, `csabaA2`, `csabaA2'`,
    `csabaB2`, `csabaB3`, `csabaA'`, `csabaB'`) and final bipartition `(csabaPartA G, csabaPartB G)`.
  - Cardinality, internal-degree, cross-degree, vertex-balance, and $\{C_3, C_5, C_7\}$-freeness
    bounds (Claims 3.3–3.5, Observation 3.6, Claim 3.7, Corollary 3.8, and Claims 3.9–3.11).
- `Papers/arxiv_2503_00644/EdgeBound.lean`:
  - Cross-degree tier partition (`csabaHighDegPart`, `csabaMidDegPart`, `csabaLowDegPart`) and
    modified graph `csabaModifiedGraph`.
  - Independence and isolation properties (Claim 3.13), edge monotonicity and $K_4$-freeness
    of `csabaModifiedGraph` (Claim 3.14), `Fin 20` counterexample and both adjusted formulations for
    Claim 3.15, auxiliary quadratic function `csabaAuxFunc`, and Step 5 final edge bound
    `card_edgeFinset_le_of_step4_bipartition`.
- `Papers/arxiv_2503_00644/RamseyTuranBound.lean`:
  - Main quantitative theorem `csaba_k4_ramsey_turan` and `not_cliqueFree_four_of_csaba_bound`
    (Theorem 1.3), plus `ramseyTuranNumber_four_le_csaba_bound`,
    `subgraphRamseyTuranNumber_completeGraph_four_le_csaba_bound`, and
    `ramseyTuranDensity_four_le`.
  - Constant-$\gamma$ corollary `luders_reiher_k4_ramsey_turan` (Theorem 1.2) and qualitative
    corollary `szemeredi_k4_ramsey_turan` (Theorem 1.1).
  - Non-complete cocktail-party joint non-vacuity witness `csabaCocktailPartyGraph` and
    `csaba_k4_ramsey_turan_cocktailParty_witness`.
- `Papers/arxiv_2503_00644.lean`: top-level umbrella module re-exporting all five paper modules.
