# `arxiv-2503.07187` — Regular Evolution Algebras Are Closed Under Subalgebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Ladra and A. Pérez-Rodríguez, *Regular evolution algebras are closed
under subalgebras* (`arXiv:2503.07187v1`, `main.tex`), exported via `Papers/arxiv_2503_07187.lean`
under namespace `Papers.arxiv_2503_07187`. All proofs are complete with zero `sorry` and depend
only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Each note below records the exact location in `main.tex`, the mathematical boundary or
quantification subtlety encountered during formalization, a compiling Lean counterexample
satisfying all remaining hypotheses, and the sharp formalized theorems.

---

### Note 1 — Lemma 1 and Equation (1) (`main.tex`, lines 150–166): Generator Scaling and $n = 1$ Properness

1. **Source location**: `main.tex`, Lemma 1 and Equation (1), lines 150–166:
   > Let $\mathcal{E}$ be a regular evolution algebra with natural basis $B = \{e_1, \dots, e_n\}$
   > and structure matrix $M_B(\mathcal{E})$. Then, the one-dimensional subspace
   > $\mathrm{span}\{\alpha_1 e_1 + \dots + \alpha_n e_n\}$ is a proper nonzero subalgebra of
   > $\mathcal{E}$ if and only if the vector $(\alpha_1, \dots, \alpha_n)$ is a non-trivial solution
   > of Equation (1), $(x_i^2) = (M_B(\mathcal{E})^t)^{-1} x$.

2. **Counterexample explanation**:
   - **Note 1a (unscaled generator in forward direction)**: Scaling $\alpha$ by any scalar
     $k \in \mathbb{K} \setminus \{0, 1\}$ leaves $\mathrm{span}\{\sum_i \alpha_i e_i\}$ unchanged,
     whereas $(x_i^2)$ scales by $k^2$ while $(M_B^t)^{-1} x$ scales by $k$ (as the proof on line
     165 acknowledges by setting $\alpha_i' = \alpha_i / k$). Over $\mathbb{Q}$ on the
     two-dimensional regular evolution algebra with identity structure matrix $I_2$, taking
     $\alpha = (2, 0)$ gives a proper nonzero one-dimensional subalgebra
     $\mathrm{span}\{2 e_1\} = \mathrm{span}\{e_1\}$, yet $(2^2, 0^2) = (4, 0) \neq (2, 0) =
     (I_2^t)^{-1}(2, 0)$.
   - **Note 1b ($n = 1$ properness in backward direction)**: When $n = 1$, $\mathcal{E} =
     \mathbb{Q} e_1$ with $e_1^2 = e_1$ is regular and $\alpha = (1)$ is a nontrivial solution of
     Equation (1), $(x_1^2) = (M_B^t)^{-1} x$, but $\mathrm{span}\{e_1\} = \mathcal{E}$ is not a
     *proper* subalgebra.

3. **Compiling Lean disproofs** (`Papers/arxiv_2503_07187/Basic.lean`):
   - `Papers.arxiv_2503_07187.not_lemma1_forward_unscaled_rat`
   - `Papers.arxiv_2503_07187.not_lemma1_backward_dim_one_rat`

4. **Sharp amended theorems** (`Papers/arxiv_2503_07187/Basic.lean`):
   - `Papers.arxiv_2503_07187.isSistSolution_iff_isNonzeroIdempotent`: nontrivial solutions of
     Equation (1) correspond exactly to nonzero idempotents $\sum_i x_i e_i$.
   - `Papers.arxiv_2503_07187.exists_oneDimSubalgebra_span_sum_iff` and
     `Papers.arxiv_2503_07187.exists_oneDimSubalgebra_span_sum_iff_sq_eq`: characterize
     one-dimensional subalgebras $\mathrm{span}\{\sum_i \alpha_i e_i\}$ in every dimension up to a
     unit scalar $k \in \mathbb{K}^\times$.
   - `Papers.arxiv_2503_07187.exists_nontrivialOneDimSubalgebra_span_sum_iff`: characterizes proper
     nonzero one-dimensional subalgebras under $2 \le |B|$.
   - `Papers.arxiv_2503_07187.sistSolutionsEquivOneDimSubalgebras` and
     `Papers.arxiv_2503_07187.sistSolutionsEquivNontrivialOneDimSubalgebras`: canonical bijections
     between solutions of Equation (1) and (proper nonzero) one-dimensional subalgebras via the
     unique nonzero idempotent `Papers.arxiv_2503_07187.oneDimIdempotent` in each one-dimensional
     subalgebra.

---

### Note 2 — Equation (2) (`main.tex`, lines 199–203): $n = 1$, $U = \bot$ Degenerate Boundary

1. **Source location**: `main.tex`, Equation (2), lines 199–203:
   > Given a regular evolution algebra $\mathcal{E}$ with natural basis $B = \{e_1, \dots, e_n\}$,
   > any subalgebra of codimension one can be written as $\mathrm{span}\{e_i, v : i \neq p, q\}$,
   > where $v \in \mathrm{span}\{e_p, e_q\}$ for some distinct indices $p, q \in \{1, \dots, n\}$.

2. **Counterexample explanation**:
   When $n = 1$, $\mathcal{E} = \mathbb{Q} e_1$ (`OfMatrix (diagMatrix (Fin 1) ℚ)`) is regular and
   its zero subalgebra $U = \{0\} = \bot$ has codimension one ($\dim_{\mathbb{Q}}(\mathcal{E}/U) = 1$,
   i.e., $\dim_{\mathbb{Q}} U + 1 = 1$), yet $\{1\}$ (`Fin 1`) contains no pair of distinct indices
   $p \neq q$. (For any *nonzero* codimension-one subalgebra $U \neq \bot$, $\dim U \ge 1$ forces
   $n = \dim U + 1 \ge 2$ automatically.)

3. **Compiling Lean disproof** (`Papers/arxiv_2503_07187/NaturalBasis.lean`):
   - `Papers.arxiv_2503_07187.not_exists_codimOne_pair_dim_one_rat`

4. **Sharp amended theorems** (`Papers/arxiv_2503_07187/NaturalBasis.lean`):
   - `Papers.arxiv_2503_07187.exists_span_diff_pair_union_singleton_of_ne_bot`: proves the
     decomposition with zero ambient-dimension hypothesis for every nonzero codimension-one
     subalgebra ($U \neq \bot$).
   - `Papers.arxiv_2503_07187.exists_span_diff_pair_union_singleton_of_finrank_add_one` and
     `Papers.arxiv_2503_07187.exists_lt_span_diff_pair_union_singleton_of_finrank_add_one`: prove
     the decomposition (with $p \neq q$ and $p < q$) for every codimension-one subalgebra when
     $2 \le |B|$.

---

### Note 3 — Proposition 5(a)–(b) (`main.tex`, lines 211–224): Missing Pair Quantification

1. **Source location**: `main.tex`, Proposition 5(a)–(b), lines 211–224:
   - Part (a), lines 212–217: for fixed distinct $p, q$ with $\mathrm{rank}\, M_{p,q} = 1$ and
     nonzero row $(\alpha, \beta)$ of $M_{p,q}$, states *"In this case, $\mathcal{E}$ has a
     subalgebra of codimension one if and only if (3), and the corresponding subalgebra is given by
     (2) with $v = \alpha e_p + \beta e_q$."*
   - Part (b), lines 219–223: for fixed distinct $p, q$ with $\mathrm{rank}\, M_{p,q} = 0$, states
     *"then the subalgebras of codimension one are (2) where $v = e_p + \lambda e_q$ ... and
     additionally $\mathrm{span}\{e_i : i \neq q\}$ when $a_{pq} = 0$ and
     $\mathrm{span}\{e_i : i \neq p\}$ when $a_{qp} = 0$."*

2. **Counterexample explanation**:
   As the proof (lines 235–245) and applications in Examples 8 and 9 (lines 269, 280) show, parts
   (a) and (b) characterize codimension-one subalgebras *of the form (2) associated to the fixed
   pair $(p, q)$* ($\mathrm{span}\{e_i, v : i \neq p, q\}$ with $0 \neq v \in
   \mathrm{span}\{e_p, e_q\}$), rather than all codimension-one subalgebras of $\mathcal{E}$ across
   other index pairs $(p', q') \neq (p, q)$:
   - **Note 3a**: Over $\mathbb{Q}$ with $n = 3 > 2$ and nonsingular structure matrix
     $$M = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 1 & 0 & 1 \end{pmatrix}$$
     ($\det M = 1$), for $(p, q) = (1, 2)$ (`(0, 1)` in `Fin 3`), $M_{1,2} = \begin{pmatrix} 1 & 0
     \end{pmatrix}$ has $\mathrm{rank}\, M_{1,2} = 1$ with unique nonzero row $(\alpha, \beta) =
     (1, 0)$, and Equation (3) fails ($0 \neq 1$). Yet $\mathcal{E}$ does possess a codimension-one
     subalgebra, namely $\mathrm{span}\{e_1, e_2\}$ (arising from $(p', q') = (2, 3)$).
   - **Note 3b**: Over $\mathbb{Q}$ with $n = 3 > 2$ and identity structure matrix $M = I_3$,
     for $(p, q) = (1, 2)$ (`(0, 1)` in `Fin 3`), $\mathrm{rank}\, M_{1,2} = 0$ and every subspace
     produced by the $(1, 2)$ clauses of 5(b) contains $e_3$. Yet $\mathrm{span}\{e_1, e_2\}$ is a
     codimension-one subalgebra of $\mathcal{E}$ not containing $e_3$ (arising from $(1, 3)$ or
     $(2, 3)$).

3. **Compiling Lean disproofs** (`Papers/arxiv_2503_07187/CodimOne.lean`):
   - `Papers.arxiv_2503_07187.not_prop5a_global_rat`
   - `Papers.arxiv_2503_07187.not_prop5b_global_rat`

4. **Sharp amended theorems** (`Papers/arxiv_2503_07187/CodimOne.lean`):
   - Per-pair $(p, q)$ rank-one and rank-zero characterizations:
     `Papers.arxiv_2503_07187.codimOneSubspace_rank_eq_one_iff`,
     `Papers.arxiv_2503_07187.exists_subalgebra_codimOneSubspace_of_rank_eq_one_iff`,
     `Papers.arxiv_2503_07187.eq_codimOneSubspace_of_row_ne_zero`,
     `Papers.arxiv_2503_07187.codimOneSubspace_sloped_rank_eq_zero_iff`,
     `Papers.arxiv_2503_07187.codimOneSubspace_ne_right_rank_eq_zero_iff`,
     `Papers.arxiv_2503_07187.codimOneSubspace_ne_left_rank_eq_zero_iff`, and
     `Papers.arxiv_2503_07187.exists_codimOneSubspace_of_rank_eq_zero_iff`.
   - Global classification and existence across all pairs $p \neq q$:
     `Papers.arxiv_2503_07187.exists_isCodimOneSubalgebra_toSubmodule_eq_iff`,
     `Papers.arxiv_2503_07187.isCodimOneSubalgebra_iff_exists_pair`, and
     `Papers.arxiv_2503_07187.exists_isCodimOneSubalgebra_iff`.

---

### Note 4 — Example 9 (`main.tex`, lines 271–281): Characteristic-$3$ Rank Drop

1. **Source location**: `main.tex`, Example 9, lines 271–281:
   > Let $\mathcal{E}$ be a regular evolution algebra over any field $\mathbb{K}$ with natural basis
   > $\{e_1, e_2, e_3, e_4\}$ and the two last columns of the structure matrix $M_B(\mathcal{E})$
   > given by $\begin{pmatrix} 1 & 2 \\ 1 & -1 \\ -3 & 2 \\ 1 & 0 \end{pmatrix}$. Notice that
   > $a_{i3}^2 a_{i4} a_{33} + a_{i4}^3 a_{43} = a_{i3}^3 a_{34} + a_{i3} a_{i4}^2 a_{44}$ for
   > $i = 1, 2$. However, $\mathrm{rank}\, M_{3,4} = \mathrm{rank}\begin{pmatrix} 1 & 2 \\ 1 & -1
   > \end{pmatrix} = 2$, what yields, by Proposition 5, that there are no subalgebras of dimension
   > three of the form $\mathrm{span}\{e_1, e_2, v\}$ with $v \in \mathrm{span}\{e_3, e_4\}$.

2. **Counterexample explanation**:
   The submatrix $M_{3,4} = \begin{pmatrix} 1 & 2 \\ 1 & -1 \end{pmatrix}$ has determinant
   $1 \cdot (-1) - 2 \cdot 1 = -3$. Over a field $\mathbb{K}$ of characteristic $3$ (such as
   $\mathbb{F}_3$), $-3 = 0$ and $2 = -1$, so both rows of $M_{3,4}$ equal $(1, -1)$ and
   $\mathrm{rank}\, M_{3,4} = 1 \neq 2$. Completing those last two columns to the unimodular matrix
   $$M = \begin{pmatrix} 1 & 0 & 1 & 2 \\ 0 & 0 & 1 & -1 \\ 0 & 0 & -3 & 2 \\ 0 & 1 & 1 & 0 \end{pmatrix}$$
   ($\det M = -1 \neq 0$ over every field $\mathbb{K}$) yields a regular $4$-dimensional evolution
   algebra over $\mathbb{F}_3$ satisfying all hypotheses of Example 9 in which
   $U = \mathrm{span}_{\mathbb{F}_3}\{e_1, e_2, e_3 - e_4\}$ **is** a three-dimensional subalgebra
   of the form $\mathrm{span}\{e_1, e_2, v\}$ with $v = e_3 - e_4 \in \mathrm{span}\{e_3, e_4\}$
   ($e_1^2 = e_1 + (e_3 - e_4)$, $e_2^2 = e_3 - e_4$, $(e_3 - e_4)^2 = e_2 + (e_3 - e_4)$).

3. **Compiling Lean disproof** (`Papers/arxiv_2503_07187/Examples.lean`):
   - `Papers.arxiv_2503_07187.exists_codimOneSubspace_example9Matrix_zmod3`

4. **Sharp amended theorems** (`Papers/arxiv_2503_07187/Examples.lean`):
   - `Papers.arxiv_2503_07187.rank_codimOneSubmatrix_example9_eq_two_iff`: proves the exact
     characterization `(codimOneSubmatrix b 2 3).rank = 2 ↔ (3 : K) ≠ 0`.
   - `Papers.arxiv_2503_07187.not_exists_codimOneSubspace_example9_of_three_ne_zero` and
     `Papers.arxiv_2503_07187.not_exists_finrank_eq_three_codimOneSubspace_example9_of_three_ne_zero`:
     prove that for every field `K` with `(3 : K) ≠ 0` and every $4$-dimensional evolution algebra
     whose structure matrix has the prescribed last two columns, no subalgebra of the form
     $\mathrm{span}\{e_1, e_2, v\}$ with $v \in \mathrm{span}\{e_3, e_4\}$ exists.

## Source & Attribution

- **Title**: *Regular evolution algebras are closed under subalgebras*
- **Author(s)**: Manuel Ladra, Andrés Pérez-Rodríguez
- **Copyright**: Copyright © 2025 Manuel Ladra, Andrés Pérez-Rodríguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07187v1 (`arXiv:2503.07187v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Source Correspondence

### Reusable Evolution Algebra Infrastructure (`PaperLib`)
- `PaperLib/Algebra/EvolutionAlgebra/Support.lean`:
  - Coordinate support `EvolutionAlgebra.support` relative to an arbitrary module basis and
    characteristic-free disjoint-support multiplication (`IsNaturalBasis.mul_eq_zero_of_disjoint_support`,
    `IsNaturalBasis.mul_self_add_of_disjoint_support`).
  - Elduque–Labra support-orthogonality criterion (`mul_eq_zero_iff_disjoint_support`,
    `mul_self_eq_zero_iff`; Elduque & Labra 2015, Remark 4.3).
  - Boudi–Cabrera Casado–Siles Molina coordinate-ideal theorem for finite-dimensional perfect
    evolution algebras (`existsUnique_finset_eq_span_of_isRightIdealSubmodule`,
    `existsUnique_finset_eq_span_of_isTwoSidedIdealSubmodule`; Boudi, Cabrera Casado & Siles Molina
    2022, Proposition 4.2).
  - Sharp three-dimensional counterexamples without perfection: non-basic two-sided ideal in a
    non-degenerate evolution algebra (`not_exists_finset_nonBasicIdeal_eq_span`) and two-dimensional
    subalgebra admitting no natural basis over any field (`not_isEvolutionAlgebra_nonEvolutionSubalg`;
    Cabrera Casado, Siles Molina & Velasco 2016, Examples 2.3 and 2.7).

### Paper Modules (`Papers/arxiv_2503_07187/`, namespace `Papers.arxiv_2503_07187`)
- `Basic.lean` — **Lemma 1 and Equation (1) (lines 150–166)** and **Equation (2) (lines 199–209)**:
  codimension-one subalgebra predicate `IsCodimOneSubalgebra`, candidate subspaces
  `codimOneSubspace`, $(n - 2) \times 2$ submatrices `codimOneSubmatrix`, nonlinear quadratic-linear
  system `IsSistSolution`, equivalence with nonzero idempotents, unique idempotent generator
  `oneDimIdempotent`, canonical bijections `sistSolutionsEquivOneDimSubalgebras` and
  `sistSolutionsEquivNontrivialOneDimSubalgebras`, and compiling disproofs plus repaired iff
  theorems for Notes 1a–1b.
- `NaturalBasis.lean` — **Theorem 2 (lines 170–185)**, **Corollary 4 (lines 192–197)**, and
  **Equation (2) canonical form (lines 199–203)**:
  pivot echelon basis construction `exists_pivot_basis_submodule`, characteristic-free proofs of
  `exists_isNaturalBasis_subalgebra_of_isPerfect` and `isEvolutionAlgebra_subalgebra_of_isPerfect`,
  pairwise-disjoint-support basis corollary `exists_basis_pairwise_disjoint_support_of_isPerfect`,
  and codimension-one generator decompositions
  `exists_span_diff_pair_union_singleton_of_ne_bot` (zero ambient-dimension hypothesis for
  $U \neq \bot$) and `exists_span_diff_pair_union_singleton_of_finrank_add_one` (plus $p < q$
  refinement `exists_lt_span_diff_pair_union_singleton_of_finrank_add_one` and $n = 1$ disproof
  `not_exists_codimOne_pair_dim_one_rat`).
- `LowDim.lean` — **Remark 3 (lines 187–189)** and **Remark 6 (lines 248–254)**:
  three-dimensional nilpotent path converse counterexample (`not_isPerfect_nilpotentPath3`,
  `mem_nontrivialSubalgebras_nilpotentPath3_iff`, `isEvolutionAlgebra_subalgebra_nilpotentPath3`),
  general maximal-nilpotency-index basic-ideal theorem ($2^{\dim - 1} + 1$,
  `existsUnique_finset_eq_span_of_isNilpotentOfIndex_max`,
  `isTwoSidedIdealSubmodule_of_isNilpotentOfIndex_max`,
  `isEvolutionAlgebra_subalgebra_of_isNilpotentOfIndex_max`; Ladra, Páez-Guillán & Pérez-Rodríguez
  2025, Corollary 3.4), and complete dimension-two subalgebra classification
  (`mem_nontrivialSubalgebras_fin2_iff`, `subalgebra_fin2_iff`,
  `mem_nontrivialSubalgebras_and_isPerfect_fin2_iff`, finiteness, and $\le 3$ bound).
- `CodimOne.lean` — **Proposition 5 (lines 205–247)** and **Corollary 7 (lines 255–262)**:
  master closure equivalence `exists_subalgebra_codimOneSubspace_iff`, rank-one necessity
  `exists_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra`, rank-one and rank-zero per-pair
  characterizations (`exists_subalgebra_codimOneSubspace_of_rank_eq_one_iff`,
  `eq_codimOneSubspace_of_row_ne_zero`, `codimOneSubspace_sloped_rank_eq_zero_iff`,
  `codimOneSubspace_ne_right_rank_eq_zero_iff`, `codimOneSubspace_ne_left_rank_eq_zero_iff`,
  `exists_codimOneSubspace_of_rank_eq_zero_iff`), global pair-quantified classification and
  existence (`exists_isCodimOneSubalgebra_toSubmodule_eq_iff`, `isCodimOneSubalgebra_iff_exists_pair`,
  `exists_isCodimOneSubalgebra_iff`), compiling disproofs for Notes 3a–3b
  (`not_prop5a_global_rat`, `not_prop5b_global_rat`), general cubic necessity
  `structureMatrix_cubic_of_codimOneSubspace`, and three-dimensional equivalences over
  algebraically closed fields, real closed fields, and $\mathbb{R}$
  (`exists_codimOneSubspace_iff_cubic_of_isAlgClosed`,
  `exists_codimOneSubspace_iff_cubic_of_isRealClosed`, `exists_codimOneSubspace_iff_cubic_real`).
- `Examples.lean` — **Example 8 (lines 264–270)** and **Example 9 (lines 271–281)**:
  irreducibility of $X^3 - X - 1 \in \mathbb{Q}[X]$ (`irreducible_X_cube_sub_X_sub_one_rat`),
  non-existence of two-dimensional subalgebras of `OfMatrix (example8Matrix ℚ)` contrasted with a
  genuine non-coordinate sloped codimension-one evolution subalgebra over $\mathbb{R}$
  (`exists_isCodimOneSubalgebra_example8Matrix_real`), unimodular $4 \times 4$ regular model
  `example9Matrix`, exact rank characterization `(codimOneSubmatrix b 2 3).rank = 2 ↔ (3 : K) ≠ 0`,
  non-existence of $\mathrm{span}\{e_1, e_2, v\}$ subalgebras when `(3 : K) ≠ 0`, and compiling
  characteristic-$3$ counterexample over `ZMod 3` (`exists_codimOneSubspace_example9Matrix_zmod3`,
  Note 4).
