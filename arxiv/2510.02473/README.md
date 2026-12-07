# Two Proofs of the Hamiltonian Cycle Identity (`arXiv:2510.02473v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hamilton Sawczuk and Edinah Gnang**, *Two Proofs of the Hamiltonian Cycle Identity* (`arXiv:2510.02473v1`, submitted 2025-10-02).

## Formalization Notes

The notes below record a summation-index discrepancy in the compiled LaTeX source `main.tex` of Hamilton Sawczuk and Edinah Gnang, *Two Proofs of the Hamiltonian Cycle Identity* (`arXiv:2510.02473v1`, 2025-10-02).

### 1. Ordered Pairs vs. Set Braces in the Hamiltonian Path Identity (`main.tex:622, 672, 676`)

#### Source statement

In the unnumbered closing theorem of Section 3 (`main.tex:619–624`, repeated at the conclusion of its proof on `main.tex:676`), the Hamiltonian path polynomial identity is written as

$$
P_{HP_n}(A) = \sum_{\{i, j\} \subseteq T \subseteq [n]} a_{j, j} \det(-A)_{[n] \setminus T} \mathrm{per}(A)_{T \setminus \{j\}, T \setminus \{i\}}.
$$

#### Discrepancy under unordered-pair summation

The summand $a_{j, j} \det(-A)_{[n] \setminus T} \mathrm{per}(A)_{T \setminus \{j\}, T \setminus \{i\}}$ is not symmetric in $i$ and $j$: $a_{j, j}$ depends on the terminal loop vertex $j$, and the rectangular submatrix rows $T \setminus \{j\}$ and columns $T \setminus \{i\}$ swap when $i$ and $j$ are interchanged. Meanwhile, the proof (`main.tex:628, 642, 645, 649, 672`) begins from the ordered double sum $\sum_{i, j \in [n]}$ (note also a minor intermediate display slip on `main.tex:672`, where $\det(-A\mathrm{diag}(\boldsymbol{x}))_S$ retains $\mathrm{diag}(\boldsymbol{x})$ after applying the differential operator, before reverting to $\det(-A)_{[n] \setminus T}$ on `main.tex:676`) and reindexes $S \subseteq [n] \setminus \{i, j\}$ via $T = [n] \setminus S$, which corresponds to summing over all **ordered pairs** $(i, j) \in [n]^2$ with $i \in T$ and $j \in T$.

If $\{i, j\} \subseteq T$ is instead read literally as a sum over unordered pairs $s \in \mathrm{Sym}^2([n])$ contained in $T$ (either over all unordered pairs $s \subseteq T$ or over strict two-element subsets $\{i, j\} \subseteq T$ with $i \neq j$), no choice of ordered representative $(i, j)$ for $s$ yields $P_{HP_n}(A)$ in general. Specifically, for $n = 2$ and the integer matrix

$$
A = \begin{pmatrix} 1 & 2 \\ 3 & 5 \end{pmatrix},
$$

there are two functional Hamiltonian paths on $\{0, 1\}$: the $(0, 1)$-path $0 \to 1 \circlearrowleft$ of weight $a_{0, 1} a_{1, 1} = 2 \cdot 5 = 10$, and the $(1, 0)$-path $1 \to 0 \circlearrowleft$ of weight $a_{1, 0} a_{0, 0} = 3 \cdot 1 = 3$, giving $P_{HP_2}(A) = 13$. Because diagonal $i = j$ contributions cancel to $0$ across $T \ni i$ when $n \ge 2$, any unordered-pair sum over $s \in \mathrm{Sym}^2(\{0, 1\})$ retains only one of the two off-diagonal ordered terms $(0, 1)$ or $(1, 0)$ and therefore evaluates to either $10$ or $3$, never $13$.

#### Compiling counterexamples and formalized repair

- **Counterexamples** (`Papers/arxiv_2510_02473/LowOrderEvaluations.lean`):
  - `Papers.arxiv_2510_02473.hamPathPoly_unordered_pair_counterexample`: proves for $A = \begin{psmallmatrix} 1 & 2 \\ 3 & 5 \end{psmallmatrix}$ over $\mathbb{Z}$ that `hamPathPoly A = 13`, whereas both the full `Sym2 (Fin 2)` sum and the strict two-element (`¬ s.IsDiag`) unordered sum under `i ≤ j` equal `10 ≠ hamPathPoly A`.
  - `Papers.arxiv_2510_02473.hamPathPoly_unordered_rep_counterexample`: proves that for **every** ordered-pair choice function `rep : Sym2 (Fin 2) → Fin 2 × Fin 2` satisfying `∀ s, s((rep s).1, (rep s).2) = s`, both unordered sums fail to equal `hamPathPoly A`.
- **Formalized repair** (`Papers/arxiv_2510_02473/HamiltonianPath.lean`):
  - `Papers.arxiv_2510_02473.hamPathIdentity`, `Papers.arxiv_2510_02473.hamPathIdentity_sum_sets`, and `Papers.arxiv_2510_02473.hamPathIdentity_fin`: prove the identity summing over all ordered pairs `(i, j)` with `i ∈ T` and `j ∈ T` for every finite index type `ι` (including `n = 1`, where the single `i = j` term gives `A 0 0`).
  - `Papers.arxiv_2510_02473.hamPathIdentity_diag_eq_zero` and `Papers.arxiv_2510_02473.hamPathIdentity_nontrivial`: prove that when `[Nontrivial ι]` (`n ≥ 2`), the diagonal `i = j` terms cancel to `0` and the sum restricts equivalently to ordered distinct pairs `i ≠ j` with `i ∈ T` and `j ∈ T`.

## Source & Attribution

- **Title**: *Two Proofs of the Hamiltonian Cycle Identity*
- **Author(s)**: Hamilton Sawczuk, Edinah Gnang
- **Copyright**: Copyright © 2025 Hamilton Sawczuk, Edinah Gnang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02473 (`arXiv:2510.02473v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2510.02473v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, and theorem in `main.tex` (`arXiv:2510.02473v1`) is formalized inside `namespace Papers.arxiv_2510_02473` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

Both proofs of the Hamiltonian cycle identity — the combinatorial inclusion-exclusion proof of Section 1 and the algebraic/differential proof via Tutte's directed matrix-tree theorem in Section 3 — are formalized independently, together with the Hamiltonian path polynomial identity at the end of Section 3 and all low-order (`n = 1, 2, 3`) polynomial evaluations and diagram examples.

See `## Formalization Notes` for a note on the summation index notation `\{i, j\} \subseteq T \subseteq [n]` in the Hamiltonian path identity (`main.tex:622, 676`), where the proof (`main.tex:628–672`) sums over ordered pairs `(i, j) \in [n]^2` with `i \in T` and `j \in T`.

## Canonical Shared Carriers

Statements and proofs are built directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Spanning cycles, cyclic sum, determinant & permanent**: `Equiv.Perm.IsSpanningCycle` and `Matrix.cyclicSum` (`PaperLib.LinearAlgebra.Matrix.CyclicPermanent`), `TauCeti.orbitCount` (`TauCeti.GroupTheory.Perm.OrbitCount.Basic`), `Matrix.det` (`Mathlib.LinearAlgebra.Matrix.Determinant.Basic`), `Matrix.permanent` (`Mathlib.LinearAlgebra.Matrix.Permanent`), and `Matrix.principalMinor` (`TauCeti.LinearAlgebra.Matrix.Minor`).
- **Directed graphs & Tutte's directed matrix-tree theorem**: `Digraph`, `Digraph.outDegree`, and `Digraph.inDegree` (`PaperLib.Combinatorics.Digraph.Basic`), together with `DirectedMultigraph`, `DirectedMultigraph.outLaplacianMatrix`, `DirectedMultigraph.IsInArborescence`, and `DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum` (`PaperLib.Combinatorics.MatrixTree.Directed`, `PaperLib.Combinatorics.MatrixTree.DirectedLaplacian`).
- **Diagonal determinant perturbation & multivariable partial derivatives**: `Matrix.det_add_diagonal` and `Matrix.det_submatrix_diagonal` (`PaperLib.LinearAlgebra.Matrix.MMatrix`, `TauCeti.LinearAlgebra.Matrix.Minor`), `MvPolynomial.pderiv`, and `MvPolynomial.iterPDeriv` (`PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial`).

## Module Map & Main Declarations

Umbrella module: `Papers/arxiv_2510_02473.lean` (`Papers.arxiv_2510_02473`).

| Module | Paper Section (`main.tex`) | Key Declarations (`Papers.arxiv_2510_02473`) |
|:--- |:--- |:--- |
| `Defs.lean` | Intro & Vocabulary (`L43–206`, `L274–279`, `L619–669`) | `edgeWeight`, `edgeMonomial`, `edgeMonomialEquiv`, `functionalDigraph`, `IsFunctionalGraph`, `functionalDigraphEquiv`, `bijective_iff_inDegree_eq_one`, `symbolicListing`, `symbolicListingPoly`, `hamCycleSet`, `isSpanningCycle_iff_orbitCount_eq_one`, `cyclicSum_eq_symbolicListing`, `permanent_eq_symbolicListing`, `IsFunctionalTreeRootedAt`, `IsFunctionalTree`, `treePoly`, `IsFunctionalPathFromTo`, `IsFunctionalPath`, `hamPathPoly`, `rectPermanent` |
| `CombinatorialProof.lean` | Section 1 (`L115–121`, `L210–269`) | `partitionTerm`, `partitionTermPoly`, `partitionTermPoly_eq_sum_filter`, `coeff_partitionTermPoly_of_not_bijective`, `coeff_partitionTermPoly_perm`, `sum_coeff_partitionTermPoly_perm`, `symbolicListingPoly_hamCycleSet_eq_sum_partitionTermPoly`, `hamCycleIdentity_combinatorial`, `hamCycleIdentity_fin`, `hamCycleIdentity_fin_zero` |
| `SymbolicBackground.lean` | Section 2 (`L272–402`) | `completeDirectedMultigraph`, `completeArborescenceEquivFunctionalTree`, `treePoly_rooted_eq_det_submatrix`, `tutte_directed_matrix_tree_theorem`, `treePoly_fin_three_example`, `determinant_sum_lemma`, `principalMinor_add_diagonal` |
| `DifferentialOperator.lean` | Section 2 (`L404–445`) & Weighted Matrix | `multiPDeriv`, `finsetPDeriv`, `finsetPDeriv_eq_multiPDeriv`, `finsetPDeriv_eq_zero_of_isHomogeneous_lt`, `finsetPDeriv_eq_C_coeff_of_isHomogeneous`, `finsetPDeriv_eq_zero_of_notMem_vars`, `multivariable_product_rule`, `multivariable_product_rule_univ`, `weightedXMatrix`, `neg_weightedXMatrix_principalMinor` |
| `SymbolicProof.lean` | Section 3, Cycle Identity (`L448–615`) | `unicyclicTildePoly`, `unicyclicRootPoly`, `principalMinor_laplacian_weightedX`, `finsetPDeriv_prod_X_comp_eq_ite`, `hamCycleEquivRootedTreeUpdate`, `finsetPDeriv_unicyclicRootPoly`, `finsetPDeriv_unicyclicRootPoly_fin`, `finsetPDeriv_sum_unicyclicRootPoly`, `unicyclic_fin_two_example`, `finsetPDeriv_prod_sum_weightedX_eq_permanent`, `hamCycleIdentity_symbolic`, `hamCycleIdentity_symbolic_fin` |
| `HamiltonianPath.lean` | Section 3, Path Identity (`L617–678`) | `isFunctionalPathFromTo_iff_sum_single_eq`, `hamPathPoly_pair_eq_finsetPDeriv`, `hamPathPoly_eq_sum_finsetPDeriv`, `hamPathIdentity_pair`, `hamPathIdentity`, `hamPathIdentity_sum_sets`, `hamPathIdentity_diag_eq_zero`, `hamPathIdentity_nontrivial`, `hamPathIdentity_fin` |
| `LowOrderEvaluations.lean` | Examples (`L51–206`) & Path Witnesses (`L619–678`) | `permanent_fin_two_example`, `cyclicSum_fin_three`, `hamCycleIdentity_fin_three_example`, `hamPathPoly_fin_one`, `hamPathPoly_fin_two`, `hamPathPoly_fin_three`, `unorderedPairTerm`, `hamPathPoly_unordered_pair_counterexample`, `hamPathPoly_unordered_rep_counterexample` |

## Notes on Standing Conventions

- In the Hamiltonian cycle identity (`main.tex:118, 215, 529`), `[n] = {1, ..., n}` and `[n - 1] = {1, ..., n - 1}` (along with the row index `n` in `main.tex:453`) carry the standing assumption `1 ≤ n`. The general theorems `hamCycleIdentity_combinatorial` and `hamCycleIdentity_symbolic` hold over any finite type `ι` equipped with a distinguished vertex `v₀ : ι`, specialized to `Fin n` under `1 ≤ n` in `hamCycleIdentity_fin` and `hamCycleIdentity_symbolic_fin` (while `hamCycleIdentity_fin_zero` records the empty `Fin 0` boundary values `0` and `1`).
- In `main.tex:153`, functions `[n] → [n]`, functional graphs on `[n]`, and edge monomials `M_{G_f}` are placed in explicit bijection via `functionalDigraphEquiv` and `edgeMonomialEquiv`.
- In `main.tex:619–638`, the Hamiltonian path polynomial `P_{HP_n}(A)` is introduced inline via functional `(i, j)`-paths and formalized as `hamPathPoly`.
