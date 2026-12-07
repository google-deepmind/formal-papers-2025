# Knapsack with Compactness: A Semidefinite Approach (`arXiv:2504.17543v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the mathematical formulations, semidefinite
relaxations, valid inequalities, polyhedral facet characterization, cutting-plane separation
procedure, quality indicators, and non-ROAD counterexamples from *Knapsack with compactness: a
semidefinite approach* by Hubert Villuendas, Mathieu Besançon, and Jérôme Malick
(`arXiv:2504.17543v2`).

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing

> Hubert Villuendas, Mathieu Besançon, and Jérôme Malick,
> *"Knapsack with compactness: a semidefinite approach"*,
> `arXiv:2504.17543` (`arXiv:2504.17543v2`, 2025), https://arxiv.org/abs/2504.17543.

Each item cites the exact location in `arXiv:2504.17543v2`, explains the discrepancy factually,
provides a verified Lean 4 counterexample on canonical matrices and knapsack polyhedra satisfying
all standing assumptions of the paper, and states the sharp amended theorem proved in Lean with
standard axioms.

---

### 1. Appendix A, Theorem 1 (lines 1150–1166)

- **Source statement (`arXiv:2504.17543v2`)**: Let $X \in \mathbb{R}^{n \times n}$ be a nonzero
  symmetric matrix such that
  $$Y = \begin{pmatrix} 1 & \mathrm{diag}(X)^\top \\ \mathrm{diag}(X) & X \end{pmatrix} \succeq 0.$$
  Then $\mathrm{rank}(X) = 1$ if and only if $X \in \{0, 1\}^{n \times n}$.
- **Note**:
  1. The backward implication (`⇐`, proved in the paper's proof text) holds: if $X \neq 0$,
     $Y \succeq 0$, and $X \in \{0, 1\}^{n \times n}$, then $X = \mathrm{diag}(X)\mathrm{diag}(X)^\top$
     has rank $1$ (`Papers.arxiv_2504_17543.rank_eq_one_of_isBinaryMatrix_of_posSemidef_sdpLiftMatrix`).
     (Note that our proof derives $X = \mathrm{diag}(X)\mathrm{diag}(X)^\top$ directly from the
     Schur complement $X - \mathrm{diag}(X)\mathrm{diag}(X)^\top \succeq 0$, avoiding the
     intermediate remark on line 1160 that $\{0, 1\}$ positive semidefinite matrices have binary
     eigenvalues — the $2 \times 2$ all-ones matrix is $\{0, 1\}$ positive semidefinite with
     eigenvalues $0$ and $2$.)
  2. The forward implication (`⇒`) does not hold when the rank condition is placed on $X$ rather
     than on the lifted block matrix $Y$. For every $n \ge 1$, the matrix
     $X = \frac{1}{2} e_0 e_0^\top$ is nonzero, symmetric, satisfies $Y \succeq 0$ (since the
     Schur complement $X - \mathrm{diag}(X)\mathrm{diag}(X)^\top = \frac{1}{4} e_0 e_0^\top \succeq 0$),
     and has $\mathrm{rank}(X) = 1$, yet $X_{00} = \frac{1}{2} \notin \{0, 1\}$.
  3. In the cited source (De Meijer and Sotirov, *SIAM J. Optim.* 34(1), 2024, Theorem 3), the
     rank-1 condition is $\mathrm{rank}(Y) = 1$ rather than $\mathrm{rank}(X) = 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2504_17543.counterexample_rank_one_not_isBinaryMatrix` (for all `n + 1`,
    in `Papers/arxiv_2504_17543/SemidefiniteTools.lean`)
  - `Papers.arxiv_2504_17543.counterexample_rank_one_not_isBinaryMatrix_fin2` (`n = 2`)
- **Sharp amended statements**:
  - `Papers.arxiv_2504_17543.rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix`: under
    `(sdpLiftMatrix X).PosSemidef`, `(sdpLiftMatrix X).rank = 1 ↔ UnitCommitment.IsBinaryMatrix X`.
  - `Papers.arxiv_2504_17543.rank_sdpLiftMatrix_eq_one_iff_isBinaryMatrix_and_rank_eq_one`: for
    `X ≠ 0` with `(sdpLiftMatrix X).PosSemidef`,
    `(sdpLiftMatrix X).rank = 1 ↔ UnitCommitment.IsBinaryMatrix X ∧ X.rank = 1`.

---

### 2. Section 2.1, Proposition 2 (lines 511–525)

- **Source statement (`arXiv:2504.17543v2`)**: Both `(mKPC)` and
  $$\min_{X \in \mathbb{S}^n_+} \left\{ c^\top \mathrm{diag}(X) \;\middle|\; X \in \mathcal{X},\;
    Y = \begin{pmatrix} 1 & \mathrm{diag}(X)^\top \\ \mathrm{diag}(X) & X \end{pmatrix} \succeq 0,\;
    \mathrm{rank}(X) = 1 \right\}$$
  yield equivalent optimal solutions via $x^\ast = \mathrm{diag}(X^\ast)$ and
  $X^\ast = x^\ast {x^\ast}^\top$.
- **Note**: Because Proposition 2 invokes the literal $\mathrm{rank}(X) = 1$ condition from
  Appendix A Theorem 1 instead of $\mathrm{rank}(Y) = 1$, non-binary rank-1 matrices remain
  feasible and can strictly undercut the binary `(mKPC)` optimum. Concretely, on $n = 3$ items with
  strictly positive weights $w = (2, 1, 1)$, strictly positive costs $c = (2, 2, 2)$, threshold
  $q = 1$, and compactness parameter $\Delta = 1$, an `(mKPC)` optimum is
  $x^\ast = (1, 0, 0)^\top$ with minimum cost $c^\top x^\ast = 2$ (alongside $(0, 1, 0)^\top$ and
  $(0, 0, 1)^\top$), whereas
  $X = \frac{1}{2} x^\ast {x^\ast}^\top$ satisfies $X \succeq 0$, $X \in \mathcal{X}$
  ($w^\top \mathrm{diag}(X) = 1 \ge q$ and $\lfloor(3 - 1 - 1)/1\rfloor X_{13} = 0 \le X_{22}$),
  $Y \succeq 0$, and $\mathrm{rank}(X) = 1$, achieving objective value
  $c^\top \mathrm{diag}(X) = 1 < 2$. Neither $\mathrm{diag}(X) = (\frac{1}{2}, 0, 0)^\top$ is
  `(mKPC)`-feasible nor is $x^\ast {x^\ast}^\top$ optimal for the literal $\mathrm{rank}(X) = 1$
  problem.
- **Lean counterexample**:
  - `Papers.arxiv_2504_17543.counterexample_literal_prop2_fin3`
    (in `Papers/arxiv_2504_17543/SemidefiniteRelaxation.lean`)
- **Sharp amended statements**:
  - `Papers.arxiv_2504_17543.isConicRankOneSDPFeasible_iff`: replacing `X.rank = 1` by
    `(sdpLiftMatrix X).rank = 1` gives exact equivalence
    `IsConicRankOneSDPFeasible w q Δ X ↔ ∃ x, IsMKPCFeasible w q Δ x ∧ X = vecMulVec x x`
    unconditionally for all $q \in \mathbb{R}$.
  - `Papers.arxiv_2504_17543.isConicRankOneSDPOptimal_vecMulVec_of_isMKPCOptimal`,
    `Papers.arxiv_2504_17543.isMKPCOptimal_diag_of_isConicRankOneSDPOptimal`, and
    `Papers.arxiv_2504_17543.conicRankOneSDPOptVal_eq_mkpcOptVal`: exact equivalence of optimal
    solutions and optimal objective values.

---

### 3. Section 3.2, Proposition 3 (lines 788–792)

- **Source statement (`arXiv:2504.17543v2`)**: Let $S$ be an insufficient subset for `(mKP)`. Then
  the insufficient subset inequality $\sum_{i \in [\![n]\!] \setminus S} x_i \ge 1$ is
  facet-defining for
  $\mathrm{conv}(\mathcal{K}) \cap \{x \in \mathbb{R}^n \mid \forall i \in S,\; x_i = 1\}$, where
  $\mathcal{K}$ denotes the set of integer feasible points of `(mKP)`.
- **Note**: Proposition 3 is adapted via the complement bijection $x \mapsto \mathbf{1} - x$
  from the classical minimal-cover facet theorem (Conforti, Cornuéjols, and Zambelli, *Integer
  Programming*, 2014, Proposition 7.1). In the classical theorem, the cover $C = S^c$ must be a
  *minimal* cover of cardinality $|C| \ge 2$ (which follows when individual item weights do not
  exceed the complementary knapsack capacity $\sum_{i=1}^n w_i - q$). Translating back to `(mKP)`,
  both conditions are needed:
  1. **Maximality of $S$**: On $n = 3$ with strictly positive weights $w = (1, 1, 1)$ and threshold
     $q = 2$, $S = \emptyset$ is an insufficient subset ($\sum_{i \in \emptyset} w_i = 0 < 2$) with
     $|S^c| = 3 \ge 2$, but is not maximal. Every feasible point $x \in \mathcal{K}$ satisfies
     $x_1 + x_2 + x_3 \ge 2$, so the restricted polytope $\mathrm{conv}(\mathcal{K})$ has full
     affine dimension $3$ while the active face $\{x \in \mathrm{conv}(\mathcal{K}) \mid x_1 + x_2 +
     x_3 = 1\}$ is empty, hence not a facet.
  2. **Complement cardinality $|S^c| \ge 2$**: On $n = 2$ with strictly positive weights
     $w = (2, 2)$ and threshold $q = 3$, $S = \{0\}$ is a *maximal* insufficient subset
     ($w_0 = 2 < 3$ and $w_0 + w_1 = 4 \ge 3$) with $|S^c| = 1$. Every feasible binary vector with
     $x_0 = 1$ must also have $x_1 = 1$, so both the restricted polytope and the active face equal
     $\{(1, 1)\}$ of affine dimension $0$, and the active face is not a proper face (facet).
- **Lean counterexamples**:
  - `Papers.arxiv_2504_17543.counterexample_prop3_nonmaximal`
    (in `Papers/arxiv_2504_17543/InsufficientSubsets.lean`)
  - `Papers.arxiv_2504_17543.counterexample_prop3_card_compl_one`
    (in `Papers/arxiv_2504_17543/InsufficientSubsets.lean`)
- **Sharp amended statements**:
  - `Papers.arxiv_2504_17543.isFacet_miscActiveFace`: for nonnegative weights `∀ i, 0 ≤ w i`,
    `IsMaximalInsufficientSubset w q S`, and `2 ≤ Sᶜ.card`, `miscActiveFace w q S` is a genuine
    polyhedral facet (`Convex.IsFacet`) of `restrictedKnapsackPolytope w q S` (with affine
    dimensions `Sᶜ.card` and `Sᶜ.card - 1`, proved in `affineDim_restrictedKnapsackPolytope` and
    `affineDim_miscActiveFace`).
  - `Papers.arxiv_2504_17543.two_le_card_compl_of_le_sum_sub`: whenever each weight satisfies the
    complementary max-knapsack capacity bound `w j ≤ (∑ i, w i) - q` and `q ≤ ∑ i, w i`, every
    insufficient subset automatically satisfies `2 ≤ Sᶜ.card`.

## Source & Attribution

- **Title**: *Knapsack with compactness: a semidefinite approach*
- **Author(s)**: Hubert Villuendas, Mathieu Besançon, Jérôme Malick
- **Copyright**: Copyright © 2025 Hubert Villuendas, Mathieu Besançon, Jérôme Malick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17543 (`arXiv:2504.17543`, formalized version `arXiv:2504.17543v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: Proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero external axiomatic assumptions.
- **Formalized mathematical scope**: Covers all mathematical definitions, optimization models,
  propositions, theorem, algorithms, solution-quality indicators, open conjectures, and concrete
  counterexamples in Sections 1–3 and Appendices A–B of `arXiv:2504.17543v2`.
- **Open conjectures**: The two open conjectures stated in the paper — Conjecture 1 in Section 2.2
  (`SDPLPRelaxationBoundConjecture`, comparing `Opt((mKPC)_SDP)` and `Opt((mKPC)_LP)`) and
  Conjecture 2 in Appendix B (`NonROADCEMConjecture`, asserting non-ROAD LP optima for the family
  `(CE)_m` for all `m ≥ 2`) — are defined as `Prop` predicates, accompanied by the unconditional
  ROAD-conditional bound chain and exact rational verification of the `m = 5` instance `(CE)_5`.
- **Empirical sections outside formal theorem scope**: Section 1.2 (qualitative statistical
  motivation), Section 4 (empirical MOSEK/HiGHS solver benchmarks and plots), and Appendix C
  (random benchmark instance sampling procedure) contain no formal mathematical theorems and are not
  modeled as Lean theorems.
- **Namespace**: All paper-specific declarations reside in `namespace Papers.arxiv_2504_17543`
  and are re-exported by `Papers/arxiv_2504_17543/Umbrella.lean`.

## Module-to-Section Mapping

| Module | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_17543/Formulations.lean` | Sections 1.1, 2.3 | Classical min-knapsack `(mKP)`, complement bijection `x ↦ 1 - x` (`Eq. (1)`) to max-knapsack, consecutive selection gaps, Figures 1–2 (`n = 7, Δ = 2`), linear vs. quadratic compactness (`Eqs. (2a)–(2b)`), `(mKPC)`, `(mKPC)_LP`, and solution quality indicators `imp`, `comp`, `frac` (`Eqs. (8)–(10)`). |
| `Papers/arxiv_2504_17543/SemidefiniteTools.lean` | Appendix A, Sections 2.1–2.2, Appendix B | Lifted `(1 + n) × (1 + n)` block matrix `sdpLiftMatrix`, Schur complement equivalence (Lemma 1), diagonal `{0, 1}` row/column identities, Appendix A Theorem 1 (`⇐` direction, counterexample to literal `⇒`, and sharp `(sdpLiftMatrix X).rank = 1` characterization), and `roadMatrix`. |
| `Papers/arxiv_2504_17543/SemidefiniteRelaxation.lean` | Sections 2.1, 2.2, 2.3 | Polyhedron $\mathcal{X}$ (`Eq. (3)`), Proposition 1 (`0 < q` and unconditional `X.rank ≤ 1`), Proposition 2 (counterexample to literal `X.rank = 1` and unconditional equivalence with `(sdpLiftMatrix X).rank = 1`), `(mKPC)_SDP`, ROAD property, Conjecture 1, `(PmKPC)`, and Lagrangian penalization (Remark 2). |
| `Papers/arxiv_2504_17543/ValidInequalities.lean` | Section 3.1, Appendix B | Sherali–Adams valid inequalities (`Eqs. (11)–(13)`), Frobenius Cauchy–Schwarz knapsack cut (`Eq. (14)`), strengthened SDP models `(mKPC)^+_SDP` and `(PmKPC)^+` with `Opt((mKPC)_LP) ≤ Opt((mKPC)^+_SDP) ≤ Opt(mKPC)`, non-ROAD family `(CE)_m`, Conjecture 2, and exact rational `(CE)_5` witnesses (`9/2 < 14/3 < 6`). |
| `Papers/arxiv_2504_17543/InsufficientSubsets.lean` | Section 3.2 (Part 1) | Insufficient and maximal insufficient subsets (Definition 1), complement bijection to minimal knapsack covers, `(MISC)` and `(MISC)_SDP` cuts across `(mKP)`, `(mKPC)`, `(mKPC)_SDP`, `(mKPC)^+_SDP`, `(PmKPC)`, and `(PmKPC)^+`, cut monotonicity, and Proposition 3 on canonical polyhedral facets (`Convex.IsFacet`). |
| `Papers/arxiv_2504_17543/SeparationProcedure.lean` | Section 3.2 (Part 2) | Combinatorial `(MISC)_SDP` separation problem (`Eq. (15)`) and equivalence to max-knapsack, greedy maximality correction (Algorithm 1), Proposition 4, LP separation relaxation, and cutting-plane separation procedure (Algorithm 2). |
| `Papers/arxiv_2504_17543/Umbrella.lean` | Umbrella & Section 3.2 bridges | Re-exports all six modules and connects `SeparatesMISCSDP`, `cutModel`, and `proposition4` directly to `IsMISCSDPValid` and `IsMaximalInsufficientSubset`. |
