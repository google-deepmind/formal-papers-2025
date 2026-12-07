# The Nilpotent Graph of a Finite-Dimensional Lie Algebra (`arXiv:2506.19758v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** David Towers, Ismael Gutierrez, Luis Fernandez
- **Paper:** *The nilpotent graph of a finite-dimensional Lie algebra*
- **Source version:** `arXiv:2506.19758v1` (2025-06-24), compiled from
  `The_nilpotent_graph_of_a_finite_dimensional_Lie_algebra.tex`
- **Root module:** `Papers/arxiv_2506_19758.lean`

## Formalization Notes

All citations refer to the compiled `.tex` source
`The_nilpotent_graph_of_a_finite_dimensional_Lie_algebra.tex`
(`arXiv:2506.19758v1`, 2025-06-24; note that `\newtheorem{definition}{Definition}[section]` has its
own counter separate from `\newtheorem{theorem}{Theorem}[section]`). Every discrepancy below is
accompanied by a compiling Lean counterexample in `Papers/arxiv_2506_19758/Errata.lean` on
finite-dimensional Lie algebras satisfying all standing assumptions of the paper, together with a
sharp amended theorem.

### 1. Section 3, Lemma 3.1 (lines 293–304): Subspace vs. nilpotent subalgebra for $\mathrm{nil}_L(x)$

* **Source claim:** For any Lie algebra $L$ and $x \in L$, the following are stated to be
  equivalent: (i) $\mathrm{nil}_L(x)$ is a subspace of $L$, (ii) $\mathrm{nil}_L(x)$ is a maximal
  nilpotent subalgebra of $L$, and (iii) $x$ is contained in a unique maximal nilpotent subalgebra.
* **Discrepancy:** Condition (i) alone does not imply (ii) or (iii):
  1. At $x = 0$ in any non-nilpotent finite-dimensional Lie algebra $L$ (for instance the
     $2$-dimensional non-abelian Lie algebra `TauCeti.LieAlgebra.AffineLine ℚ`), $\mathrm{nil}_L(0) = L$
     is a subspace (and Lie subalgebra), yet $L$ is not nilpotent and $0$ lies in distinct maximal
     nilpotent subalgebras $\mathbb{Q}\cdot \mathrm{dilation}$ and $\mathbb{Q}\cdot \mathrm{translation}$.
  2. Even for a nonzero element $x \notin \mathrm{nil}(L)$, $\mathrm{nil}_L(x)$ can be a
     non-nilpotent Lie subalgebra: in $L = \mathrm{JordanSolvable3}\,\mathbb{Q} \times
     \mathrm{AffineLine}\,\mathbb{Q}$ (dimension $5$), taking $x = (0, \mathrm{dilation})$ gives
     $x \ne 0$, $x \notin \mathrm{nil}(L)$, and $\mathrm{nil}_L(x) = \mathrm{JordanSolvable3}\,\mathbb{Q}
     \times \mathbb{Q}\cdot \mathrm{dilation}$, which is a $4$-dimensional Lie subalgebra that is
     solvable but not nilpotent, so no maximal nilpotent subalgebra equals $\mathrm{nil}_L(x)$.
  3. The proof note in line 303 ("if $U, V$ are subspaces, then $U \cup V$ is a subspace iff
     $U \subseteq V$ or $V \subseteq U$") also does not hold verbatim for unions of more than two
     maximal nilpotent subalgebras (or over small finite fields); the sharp equivalence works directly
     on maximal nilpotent subalgebras.
* **Counterexamples:** `Papers.arxiv_2506_19758.not_isNilpotent_nilpotentizerAt_affineLine_zero` and
  `Papers.arxiv_2506_19758.not_isNilpotent_nilpotentizerAt_jordanSolvable3_prod`
  (`Papers/arxiv_2506_19758/Errata.lean`).
* **Adjusted formulation:** Replacing condition (i) with "`nil_L(x)` is a nilpotent Lie subalgebra of `L`"
  yields an unconditional equivalence for every finite-dimensional Lie algebra over any field:
  `Papers.arxiv_2506_19758.nilpotentizerAt_subalgebra_isNilpotent_tfae`
  (`Papers/arxiv_2506_19758/NilpotentGraph.lean`).

### 2. Section 3, Lemma 3.2(v) (line 312): Symmetry when $\mathrm{nil}_L(x)$ is a subalgebra

* **Source claim:** If $\mathrm{nil}_L(x)$ is a subalgebra of $L$ and $y \in \mathrm{nil}_L(x)$, then
  $\mathrm{nil}_L(y) = \mathrm{nil}_L(x)$.
* **Discrepancy:** Even when $x, y$ are nonzero elements outside $\mathrm{nil}(L)$ and
  $\mathrm{nil}_L(x)$ is an abelian (hence nilpotent) Lie subalgebra, an element
  $y \in \mathrm{nil}_L(x)$ can belong to additional nilpotent subalgebras not containing $x$, so
  $\mathrm{nil}_L(y)$ can strictly contain $\mathrm{nil}_L(x)$ (or fail to be a subalgebra).
  Specifically, in the $6$-dimensional semisimple Lie algebra
  $L = \mathfrak{sl}_2(\mathbb{Q}) \times \mathfrak{sl}_2(\mathbb{Q})$ with
  $\mathrm{nil}(L) = \{0\}$, let $h = E_{00} - E_{11} \in \mathfrak{sl}_2(\mathbb{Q})$,
  $x = (h, h)$, and $y = (h, 0)$. Then $\mathrm{nil}_L(x) = \mathbb{Q}h \times \mathbb{Q}h$ is
  a $2$-dimensional abelian subalgebra and $y \in \mathrm{nil}_L(x)$, whereas
  $(h, E_{01}) \in \mathrm{nil}_L(y) \setminus \mathrm{nil}_L(x)$, so
  $\mathrm{nil}_L(y) \ne \mathrm{nil}_L(x)$.
* **Counterexample:** `Papers.arxiv_2506_19758.nilpotentizerAt_ne_of_mem_abelian_sl_fin_two_prod`
  (`Papers/arxiv_2506_19758/Errata.lean`).
* **Adjusted formulation:** Assuming *both* $\mathrm{nil}_L(x)$ and $\mathrm{nil}_L(y)$ are nilpotent Lie
  subalgebras of $L$ (as occurs under the global hypothesis that every pointwise nilpotentizer is a
  nilpotent subalgebra) yields $\mathrm{nil}_L(y) = \mathrm{nil}_L(x)$:
  `LieAlgebra.nilpotentizerAt_eq_of_isNilpotent_subalgebra`
  (`PaperLib/Algebra/Lie/Nilpotentizer.lean`).

### 3. Section 4, Example 4.2 (lines 678–682): Invertible matrices of $\mathfrak{t}(2, \mathbb{F}_3)$ outside the graph components

* **Source claim:** "In $\mathfrak{t}(2, \mathbb{F}_3)$, there exist $12$ invertible matrices. The
  only one that does not live in one of the components is $A = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}$."
* **Discrepancy:** While $\mathfrak{t}(2, \mathbb{F}_3)$ indeed contains $12$ invertible matrices
  ($2 \cdot 2 \cdot 3 = 12$) and the four connected components of
  $\Gamma_{\mathfrak{N}}(\mathfrak{t}(2, \mathbb{F}_3))$ together contain $10$ invertible matrices
  ($2 + 2 + 2 + 4$), the two invertible scalar matrices outside the components are **both**
  $I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ and
  $2I_2 = \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}$, both lying in
  $\mathrm{nil}(\mathfrak{t}(2, \mathbb{F}_3)) = Z(\mathfrak{t}(2, \mathbb{F}_3))$.
* **Counterexample:**
  `Papers.arxiv_2506_19758.exists_two_invertible_mem_nilpotentizer_upperTriangularFinTwo_zmod3`
  (`Papers/arxiv_2506_19758/Errata.lean`).
* **Corrected statement:** `Papers.arxiv_2506_19758.upperTriangularFinTwo_nilpotentGraph_zmod3`
  (`Papers/arxiv_2506_19758/UpperTriangular.lean`), characterizing the invertible elements of
  $\mathrm{nil}(\mathfrak{t}(2, \mathbb{F}_3))$ as exactly $\{I_2, 2I_2\}$.

### 4. Section 6, Example 6.3 (lines 892–894): Diagonal subalgebra of $\mathfrak{sl}_n(\mathbb{F}_q)$ for $n \ge 3$

* **Source claim:** For $L = \mathfrak{sl}_n(\mathbb{F}_q)$ ($q = p^a$, $p \nmid n$) and $U$ the
  subalgebra of diagonal matrices in $L$, $C_L(x) = U$ for every $0 \ne x \in U$ (i.e. $U$ is
  strongly self-centralizing).
* **Discrepancy:** This holds for $n = 2$ (with $p \ne 2$), where $U$ is $1$-dimensional and
  spanned by $E_{00} - E_{11}$, which has distinct diagonal entries when $2 \ne 0$. For every
  $n \ge 3$ (even with $p \nmid n$, e.g. $\mathfrak{sl}_3(\mathbb{F}_5)$), $U$ is not strongly
  self-centralizing: the nonzero diagonal matrix $x = E_{00} + E_{11} - 2E_{22} \in U$ has equal
  first two diagonal entries, so $[x, E_{01}] = (x_{00} - x_{11})E_{01} = 0$, giving
  $E_{01} \in C_L(x) \setminus U$.
* **Counterexamples:**
  `Papers.arxiv_2506_19758.not_isStronglySelfCentralizing_diagonalCartan_sl_fin_add_three`
  (general $n = m + 3 \ge 3$ over any field $K$) and
  `Papers.arxiv_2506_19758.not_isStronglySelfCentralizing_diagonalCartan_sl_fin_three_zmod5`
  ($\mathfrak{sl}_3(\mathbb{F}_5)$ with $5 \nmid 3$) in `Papers/arxiv_2506_19758/Errata.lean`.
* **Adjusted formulation:** For $n = 2$ over any field $K$ with $(2 : K) \ne 0$, the diagonal Cartan
  subalgebra of $\mathfrak{sl}_2(K)$ is proper, nonzero, and strongly self-centralizing:
  `Papers.arxiv_2506_19758.isStronglySelfCentralizing_diagonalCartan_fin_two`
  (`Papers/arxiv_2506_19758/StronglySelfCentralizing.lean`).

## Source & Attribution

- **Title**: *The nilpotent graph of a finite-dimensional Lie algebra*
- **Author(s)**: David Towers, Ismael Gutierrez, Luis Fernandez
- **Copyright**: Copyright © 2025 David Towers, Ismael Gutierrez, Luis Fernandez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19758 (`arXiv:2506.19758v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, example, and remark in Sections 2–6 of the compiled
`.tex` source is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and no extra axioms or unproved external pillars. Four statement
discrepancies discovered during formalization (Lemma 3.1, Lemma 3.2(v), the invertible-matrix
uniqueness remark in Example 4.2, and Example 6.3 for $n \ge 3$) are paired with compiling
counterexamples and sharp amended theorems; see `## Formalization Notes`.

Section 6 concludes with open questions (two of which—relating to $\mathrm{nil}(L)$ and Theorem 3.4(ii)
over infinite prime-characteristic fields—are subsumed by the general `PaperLib` result
`LieAlgebra.nilpotentizer_eq_hypercenter`), and Appendix A gives a SageMath/GAP pseudocode algorithm
that directly implements the adjacency test formalized in `Papers.arxiv_2506_19758.nilpotentGraph`
and `Papers.arxiv_2506_19758.nonNilpotentGraph`.

Three routine formalization notes clarify tacit standing conventions in the source without affecting
mathematical truth:
* **Section 2 $\mathfrak{t}(n, F)$ example** (`upperTriangular_isSolvable_not_isNilpotent`):
  non-nilpotency requires $n \ge 2$ (`2 ≤ n`), since $\mathfrak{t}(0, F)$ and $\mathfrak{t}(1, F)$
  are abelian and hence nilpotent.
* **Theorem 6.5** (`not_connected_nilpotentGraph_of_isStronglySelfCentralizing`,
  `card_nilradical_sub_one_le_cliqueNum_of_isStronglySelfCentralizing`): requires the strongly
  self-centralizing subalgebra $U$ to be proper and nonzero (`U ≠ ⊥`, `U ≠ ⊤`; note that under the
  standing non-nilpotency hypothesis `¬ LieRing.IsNilpotent L` of $\Gamma_{\mathfrak{N}}(L)$,
  `U ≠ ⊤` holds automatically because every strongly self-centralizing subalgebra is abelian by
  `LieSubalgebra.isLieAbelian_of_isStronglySelfCentralizing`); moreover, our proof establishes
  $\mathrm{nil}(L) = \{0\}$ directly from part (1) rather than via Theorem 3.4(ii), so part (3)
  holds for finite Lie algebras in arbitrary characteristic.
* **Lemma 3.6** (`nilpotentizer_eq_bot_of_isSimple`, `nilpotentizer_eq_bot_of_isSemisimple`) and
  **Theorem 2.2** (`instIsCharacteristicEngelElementIdeal`,
  `engelElementIdeal_le_nilradical`): proved over arbitrary
  infinite fields (generalizing the characteristic-$0$ and characteristic-$p > 3$ statements in the
  source).

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/Algebra/Lie/Hypercenter.lean` | Upper central series `LieAlgebra.ucs`, hypercenter `LieAlgebra.hypercenter`, coincidence with `maxNilpotentIdeal`, hypercentral nilpotency lifting, and characteristic Engel ideal `LieAlgebra.engelElementIdeal` (Sec. 2 & Thm. 3.4(i)) |
| `PaperLib/Algebra/Lie/Nilpotentizer.lean` | Pointwise/global nilpotentizers `LieAlgebra.nilpotentizerAt` / `LieAlgebra.nilpotentizer`, quotients, equivalences, products, coincidence with `hypercenter` and `center`, and `LieSubalgebra.IsStronglySelfCentralizing` (Sec. 2–6) |
| `Papers/arxiv_2506_19758/NilpotentGraph.lean` | Graph definitions (`Papers.arxiv_2506_19758.nilpotentGraph`, `Papers.arxiv_2506_19758.nonNilpotentGraph`), equivalence transport, degree formula, non-star property, non-Eulerianity criterion and 6D `ZMod 2` witness, cliques, Lemma 3.1 repair, and reductive splitting (Sec. 3, 4, 6) |
| `Papers/arxiv_2506_19758/UpperTriangular.lean` | Section 2 matrix/affine-line examples and full classification of $\Gamma_{\mathfrak{N}}(\mathfrak{t}(2, F_q))$: Lemma 4.4, Theorem 4.5, Corollary 4.6, Examples 4.1, 4.2, 6.6, and Remark 4.3 (Sec. 2, 4, 6) |
| `Papers/arxiv_2506_19758/DirectSums.lean` | Product adjacency bridge, connectedness of $\Gamma_{\mathfrak{N}}(L_1 \times L_2)$ (Prop. 5.3 + concrete witness), and component/connectedness invariance under nilpotent factors (Thm. 5.4) |
| `Papers/arxiv_2506_19758/StronglySelfCentralizing.lean` | `Papers.arxiv_2506_19758.DilatedPlane` (Ex. 6.2), sharp $n = 2$ diagonal Cartan of $\mathfrak{sl}_2$ (Ex. 6.3), clique-number bounds (Lem. 6.4), Theorem 6.5(2)–(3), and concrete intended-domain witnesses |
| `Papers/arxiv_2506_19758/Errata.lean` | Compiling counterexamples for Lemma 3.1, Lemma 3.2(v), Example 4.2 invertible scalar matrices, and Example 6.3 for $n \ge 3$ |
| `Papers/arxiv_2506_19758.lean` | Root module re-exporting the paper modules |

## Section-to-Declaration Correspondence

* **Section 2 (Preliminaries):**
  * Matrix & 2D examples (`\mathfrak{u}(n,F)`, `\mathfrak{t}(n,F)`, `AffineLine`):
    `Papers.arxiv_2506_19758.strictUpperTriangular_isNilpotent`,
    `Papers.arxiv_2506_19758.upperTriangular_isSolvable_not_isNilpotent`,
    `Papers.arxiv_2506_19758.affineLine_solvable_not_isNilpotent`
  * Lemma 2.1: `LieIdeal.inf_center_ne_bot_of_ne_bot`
  * Theorem 2.2: `LieAlgebra.instIsCharacteristicEngelElementIdeal`,
    `LieAlgebra.engelElementIdeal_le_nilradical`
* **Section 3 (Nilpotentizers):**
  * Definition 3.1: `LieAlgebra.nilpotentizerAt`, `LieAlgebra.nilpotentizer`
  * Union of maximal nilpotent subalgebras remark:
    `Papers.arxiv_2506_19758.nilpotentizerAt_eq_biUnion_maximal_isNilpotent`
  * Lemma 3.1 (repaired): `Papers.arxiv_2506_19758.nilpotentizerAt_subalgebra_isNilpotent_tfae`
    (counterexamples in `Errata`)
  * Lemma 3.2(i)–(vi): `LieAlgebra.nilpotentizer_subset_nilpotentizerAt`,
    `LieAlgebra.nilpotentizerAt_map_mkQ_subset`,
    `LieAlgebra.nilpotentizerAt_map_mkQ_eq_of_le_hypercenter`,
    `LieAlgebra.forall_nilpotentizerAt_subalgebra_iff_of_le_hypercenter`,
    `LieAlgebra.nilpotentizerAt_eq_of_isNilpotent_subalgebra` (repaired; counterexample in `Errata`),
    `LieAlgebra.nilpotentizerAt_map_equiv`
  * Lemma 3.3: `LieAlgebra.nilpotentizer_subset_engelSet`
  * Theorem 3.4: `LieAlgebra.isNilpotent_lieSpan_insert_hypercenter`,
    `LieAlgebra.nilpotentizer_eq_hypercenter_charZero`, `LieAlgebra.nilpotentizer_eq_hypercenter`
  * Lemma 3.5: `LieAlgebra.nilpotentizer_subset_nilradical_of_isNilpotent_derivedSeries`
  * Lemma 3.6: `LieAlgebra.nilpotentizer_eq_bot_of_isSimple`,
    `LieAlgebra.nilpotentizer_eq_bot_of_isSemisimple`
  * Remark 3.7: `Papers.arxiv_2506_19758.reductive_prod_isSemisimple`
  * Lemma 3.8: `LieAlgebra.nilpotentizer_eq_center_of_hasCentralRadical`
* **Section 4 (The nilpotent graph):**
  * Definition 4.1: `Papers.arxiv_2506_19758.nilpotentGraph`,
    `Papers.arxiv_2506_19758.nilpotentGraphIsoOfEquiv`,
    `Papers.arxiv_2506_19758.three_le_natCard_nilpotentGraph_of_nonempty`
  * Example 4.1: `Papers.arxiv_2506_19758.upperTriangularFinTwo_nilpotentGraph_zmod2`
  * Example 4.2: `Papers.arxiv_2506_19758.upperTriangularFinTwo_nilpotentGraph_zmod3`
    (formalization note on invertible scalars in `Errata`)
  * Remark 4.3: `Papers.arxiv_2506_19758.upperTriangularFinTwo_nilpotentGraph_gf4_zmod5`
  * Lemma 4.4: `Papers.arxiv_2506_19758.nilpotentizerAt_upperTriangularFinTwo_subalgebra`
  * Theorem 4.5: `Papers.arxiv_2506_19758.connectedComponentEquivOptionUpperTriangularFinTwo`,
    `Papers.arxiv_2506_19758.card_connectedComponent_upperTriangularFinTwo`,
    `Papers.arxiv_2506_19758.connectedComponent_iso_top_upperTriangularFinTwo`
  * Corollary 4.6: `Papers.arxiv_2506_19758.isRegularOfDegree_nilpotentGraph_upperTriangularFinTwo`
  * Lemma 4.7: `Papers.arxiv_2506_19758.degree_nilpotentGraph`,
    `Papers.arxiv_2506_19758.not_isUniversal_nilpotentGraph`,
    `Papers.arxiv_2506_19758.isEmpty_iso_star_nilpotentGraph`
  * Corollary 4.8: `Papers.arxiv_2506_19758.odd_degree_nilpotentGraph`,
    `Papers.arxiv_2506_19758.not_exists_isEulerian_nilpotentGraph`,
    `Papers.arxiv_2506_19758.not_hasCycleDecomposition_nilpotentGraph`,
    `Papers.arxiv_2506_19758.witness_not_isEulerian_affineLine_prod_diagonalCartan`
  * Lemma 4.9: `Papers.arxiv_2506_19758.isClique_nilpotentGraph_of_isNilpotent`
* **Section 5 (Direct Sums):**
  * Lemma 5.1: `LieAlgebra.isNilpotent_lieSpan_pair_prod_iff`,
    `Papers.arxiv_2506_19758.nilpotentGraph_prod_adj_iff`
  * Corollary 5.2 & finite sums: `LieAlgebra.nilpotentizer_prod`, `LieAlgebra.nilpotentizer_pi`
  * Proposition 5.3: `Papers.arxiv_2506_19758.connected_nilpotentGraph_prod`,
    `Papers.arxiv_2506_19758.witness_connected_nilpotentGraph_affineLine_prod`
  * Theorem 5.4:
    `Papers.arxiv_2506_19758.connectedComponentProdNilpotentEquiv`,
    `Papers.arxiv_2506_19758.natCard_connectedComponent_prod_nilpotent`,
    `Papers.arxiv_2506_19758.connected_nilpotentGraph_prod_nilpotent_iff`,
    `Papers.arxiv_2506_19758.connected_nilpotentGraph_iff_forall_prod_nilpotent`
* **Section 6 (Strongly self-centralising subalgebras & non-nilpotent graph):**
  * Definition 6.1: `LieSubalgebra.IsStronglySelfCentralizing`,
    `LieSubalgebra.isStronglySelfCentralizing_map_equiv`
  * Example 6.1: `LieAlgebra.AffineLine.isStronglySelfCentralizing_dilationSpan`
  * Example 6.2: `Papers.arxiv_2506_19758.DilatedPlane`,
    `Papers.arxiv_2506_19758.DilatedPlane.planeSubalgebra`,
    `Papers.arxiv_2506_19758.DilatedPlane.isStronglySelfCentralizing_planeSubalgebra`
  * Example 6.3: `Papers.arxiv_2506_19758.isStronglySelfCentralizing_diagonalCartan_fin_two`
    (sharp $n = 2$ repair; $n \ge 3$ counterexamples in `Errata`)
  * Lemma 6.4:
    `Papers.arxiv_2506_19758.ncard_sdiff_nilpotentizer_le_cliqueNum_of_isNilpotent`,
    `Papers.arxiv_2506_19758.ncard_nilradical_sdiff_nilpotentizer_le_cliqueNum`
  * Theorem 6.5:
    `LieSubalgebra.nilpotentizerAt_eq_of_isStronglySelfCentralizing`,
    `Papers.arxiv_2506_19758.not_connected_nilpotentGraph_of_isStronglySelfCentralizing`,
    `Papers.arxiv_2506_19758.card_nilradical_sub_one_le_cliqueNum_of_isStronglySelfCentralizing`,
    `Papers.arxiv_2506_19758.witness_stronglySelfCentralizing_dilatedPlane`,
    `Papers.arxiv_2506_19758.witness_stronglySelfCentralizing_sl_fin_two`
  * Definition 6.2: `Papers.arxiv_2506_19758.nonNilpotentGraph`,
    `Papers.arxiv_2506_19758.nonNilpotentGraph_connected_of_not_connected`
  * Example 6.6: `Papers.arxiv_2506_19758.connected_nonNilpotentGraph_upperTriangularFinTwo_zmod2`
