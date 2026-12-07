# Analog and Symbolic Computation through the Koopman Framework (`arXiv:2510.05863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Francesco Caravelli and Jean-Charles Delvenne, *"Analog and Symbolic
Computation through the Koopman Framework"*, `arXiv:2510.05863v1`, *Journal of Physics: Complexity*
**7** 025012 (2026).

---

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered while formalizing
Francesco Caravelli and Jean-Charles Delvenne, *"Analog and Symbolic Computation through the Koopman
Framework"*, `arXiv:2510.05863v1` (https://arxiv.org/abs/2510.05863), *J. Phys. Complex.* **7**
025012 (2026), from `main2.tex`.

---

### 1. Section 3 (`main2.tex`, lines 377 and 385–400): Sign Condition $\lambda > 1$ in the Clopen Resolvent-Reachability Equivalence

- **Source location (`arXiv:2510.05863v1`)**: `main2.tex`, Section 3,
  equations on lines 386–399 (following the Neumann series for $|\lambda| > 1$ on line 377 and
  preceding Definition 2 on lines 404–410).
- **Source statement**: For clopen sets $A, B \subset X$ with characteristic functions
  $g_A = \chi_A$ and $g_B = \chi_B$, the text asserts that
  $((\lambda I - \mathcal{K})^{-1} g_B)(x) \neq 0 \iff \exists t \in \mathbb{N},\,
  \mathbf{F}^t(x) \in B$, and consequently $g_A (\lambda I - \mathcal{K})^{-1} g_B \neq 0$ if and
  only if there exists an orbit starting in $A$ that eventually intersects $B$, under the parameter
  domain $\lambda \in \mathbb{Q}$ with $|\lambda| > 1$.
- **Mathematical note**: When $\lambda > 1$, every term $\lambda^{-1 - t} \chi_B(\mathbf{F}^t(x))$
  in the Neumann series is nonnegative, so the sum vanishes if and only if every term vanishes.
  However, when $\lambda \in \mathbb{Q}$ satisfies $\lambda < -1$ (which still satisfies
  $|\lambda| > 1$), the weights $\lambda^{-t}$ alternate in sign, allowing positive and negative
  contributions along a trajectory visiting $B$ infinitely many times to cancel identically to zero.
  Note that Theorem 1 itself (`Papers.arxiv_2510_05863.rePred_koopmanHaltingProblem`) holds as
  stated for **all** $\lambda \in \mathbb{Q}$ with $|\lambda| > 1$ without modification; only the
  set-to-set reachability equivalence requires $\lambda > 1$.
- **Lean counterexample & amended statements**:
  - Counterexample on Cantor space `ℕ → Fin 3` for $\lambda = -3/2 \in \mathbb{Q}$ ($|\lambda| =
    3/2 > 1$): `Papers.arxiv_2510_05863.exists_neg_lambda_reachability_cancellation` in
    `Papers/arxiv_2510_05863/KoopmanBasics.lean` constructs a continuous map
    $F : C(\mathbb{N} \to \mathrm{Fin}\,3, \mathbb{N} \to \mathrm{Fin}\,3)$ and nonempty clopen
    cylinders $A, B$ such that every orbit starting in $A$ enters $B$ at $t = 1$, yet
    $\chi_A \cdot (\lambda I - \mathcal{K})^{-1} \chi_B = 0$ identically in
    $C(\mathbb{N} \to \mathrm{Fin}\,3, \mathbb{C})$.
  - Repaired equivalences for real $\lambda > 1$:
    `Papers.arxiv_2510_05863.koopmanResolvent_clopenIndicator_ne_zero_iff` and
    `Papers.arxiv_2510_05863.clopenIndicator_mul_koopmanResolvent_ne_zero_iff` in
    `Papers/arxiv_2510_05863/KoopmanBasics.lean`.

---

### 2. Section 3 (`main2.tex`, lines 426–429): Prefactor in the Displayed Neumann Series Inside the Proof of Theorem 1

- **Source location (`arXiv:2510.05863v1`)**: `main2.tex`, Section 3,
  proof of Theorem 1, displayed equation on lines 427–428.
- **Source statement**: Inside the proof of Theorem 1, the Neumann expansion is written as
  $g_a (\lambda I - \mathcal{K})^{-1} g_b = \lambda \sum_{n=0}^{\infty} g_a (\lambda^{-1}
  \mathcal{K})^n g_b$, whereas line 377 writes
  $(\lambda I - \mathcal{K})^{-1} = \lambda^{-1} \sum_{k=0}^{\infty} \lambda^{-k} \mathcal{K}^k$.
- **Mathematical note**: Factoring $(\lambda I - \mathcal{K})^{-1} = \lambda^{-1} (I - \lambda^{-1}
  \mathcal{K})^{-1}$ gives the prefactor $\lambda^{-1}$ rather than $\lambda$. Because
  $\lambda \neq 0$ for $|\lambda| > 1$, this prefactor does not affect vanishing or recursive
  enumerability in Theorem 1.
- **Lean counterexample & amended statements**:
  - Counterexample on Cantor space `ℕ → Bool` for $\lambda = 2$, $F = \mathrm{id}$, and
    $g_a = g_b = 1$ (where $g_a (\lambda I - \mathcal{K})^{-1} g_b = 1 \neq 4 = \lambda
    \sum_{n=0}^{\infty} g_a (\lambda^{-1} \mathcal{K})^n g_b$):
    `Papers.arxiv_2510_05863.exists_neumann_prefactor_discrepancy` in
    `Papers/arxiv_2510_05863/KoopmanBasics.lean`.
  - Exact $\lambda^{-1}$-prefactored identity and geometric tail bound:
    `Papers.arxiv_2510_05863.koopmanResolvent_eq_tsum` and
    `Papers.arxiv_2510_05863.norm_koopmanResolvent_sub_partialSum_le` in
    `Papers/arxiv_2510_05863/KoopmanBasics.lean`, used in
    `Papers.arxiv_2510_05863.rePred_koopmanHaltingProblem`
    (`Papers/arxiv_2510_05863/KoopmanHaltingRE.lean`).

---

### 3. Section 5.2 (`main2.tex`, lines 647–665): Global vs. Restricted Invariance of $\chi_{\Omega_h}$ vs. $\chi_{B(\Omega_h)}$

- **Source location (`arXiv:2510.05863v1`)**: `main2.tex`, Section
  5.2, Definition 4 (*Halting state*, lines 647–665), compared with Section 5.4 (lines 800–825).
- **Source statement**: Definition 4 defines a halting region $\Omega_h \subseteq X$ by forward
  absorption $F(\Omega_h) \subseteq \Omega_h$ and writes $\mathcal{K} \chi_{\Omega_h} =
  \chi_{\Omega_h}$. Section 5.4 (lines 800–811) subsequently clarifies that $\mathcal{K}
  \chi_{\Omega_h}(x) = \chi_{\Omega_h}(x) = 1$ holds *restricted to* $x \in \Omega_h$, whereas
  global invariance on all of $X$ holds for the characteristic function $\chi_{B(\Omega_h)}$ of the
  basin of attraction $B(\Omega_h) = \{x \in X \mid \exists n \in \mathbb{N},\, F^n(x) \in
  \Omega_h\}$ (Theorem 3, lines 813–825).
- **Mathematical note**: Forward invariance $F(\Omega_h) \subseteq \Omega_h$ is equivalent to
  $\Omega_h \subseteq F^{-1}(\Omega_h)$, i.e. $\chi_{\Omega_h} \le \mathcal{K} \chi_{\Omega_h}$ on
  $\{0, 1\}$-valued indicators. Equality $\mathcal{K} \chi_{\Omega_h} = \chi_{\Omega_h}$ on all of
  $X$ holds if and only if $F^{-1}(\Omega_h) = \Omega_h$ (no external state transitions into
  $\Omega_h$). By contrast, the basin $B(\Omega_h)$ always satisfies $F^{-1}(B(\Omega_h)) =
  B(\Omega_h)$, so $\mathcal{K} \chi_{B(\Omega_h)} = \chi_{B(\Omega_h)}$ holds pointwise on all of
  $X$ (note also that on line 824 of the proof of Theorem 3, outside $B(H)$ one in fact has
  $F(x) \notin B(H)$ and hence $(\mathcal{K} \chi_{B(H)})(x) = 0 = \chi_{B(H)}(x)$ pointwise as
  well).
- **Lean counterexample & amended statements**:
  - Counterexamples on binary Cantor space `ℕ → Bool` (with a coarse-grained partition into two
    nonempty clopen cylinders and continuous map $F$) and on `Bool`:
    `Papers.arxiv_2510_05863.exists_cantor_absorbing_clopenIndicator_not_eigenfunction` and
    `Papers.arxiv_2510_05863.exists_absorbing_indicator_not_eigenfunction` in
    `Papers/arxiv_2510_05863/HaltingEigenspace.lean`.
  - Restricted invariance on $\Omega_h$ and global basin invariance / multiplicity theorems:
    `Papers.arxiv_2510_05863.IsAbsorbing.stateKoopman_setIndicator_eq_of_mem`,
    `Papers.arxiv_2510_05863.IsDrivenAbsorbing.drivenKoopman_setIndicator_eq_one_of_mem`,
    `Papers.arxiv_2510_05863.IsAbsorbing.stateKoopman_basinIndicator`,
    `Papers.arxiv_2510_05863.IsAbsorbing.koopmanCLM_clopenIndicator_basin`,
    `Papers.arxiv_2510_05863.card_le_rank_koopmanEigenspace_one`,
    `Papers.arxiv_2510_05863.card_le_finrank_koopmanEigenspace_one`, and
    `Papers.arxiv_2510_05863.card_le_rank_koopmanCLM_eigenspace_one` in
    `Papers/arxiv_2510_05863/HaltingEigenspace.lean`.

---

### 4. Section 6 (`main2.tex`, lines 891–911): Neighborhood Containment ($n \ge 2$) vs. Subbasis Generation and Radius $n = 1$ in Proposition 1

- **Source location (`arXiv:2510.05863v1`)**: `main2.tex`, Section 6,
  line 893 and Proposition 1 with proof (lines 903–911).
- **Source statement**: Line 893 defines the open dynamical balls $B(q, n) = \{ q' \in Q: d(q, q')
  < n \}$ for $n \ge 1$, and Proposition 1 states that *"the topology generated by the open balls
  $B(q, n)$ coincides with the dynamical topology $\mathcal{T}$"* (in which $O \subseteq Q$ is open
  iff $q \in O \land (q, q') \in E \implies q' \in O$).
- **Mathematical note**: Two distinct topological subtleties arise:
  1. *Radius $n = 1$ singleton collapse*: Because $d(q, q') = 0 \iff q = q'$, the strict inequality
     $d(q, q') < 1$ holds iff $q' = q$, so $B(q, 1) = \{q\}$ is always a singleton. Allowing
     $n = 1$ therefore collapses both subbasis generation (`TopologicalSpace.generateFrom`) and the
     metric-style neighborhood-containment condition ($\forall q \in O,\, \exists n \ge 1,\,
     B(q, n) \subseteq O$) to the discrete topology on $Q$, which strictly refines $\mathcal{T}$
     whenever $G$ has any edge $(q, q') \in E$ with $q \neq q'$ (so line 910's step
     inferring $B(q, 2) \subseteq O$ from $\exists n,\, B(q, n) \subseteq O$).
  2. *Neighborhood containment ($n \ge 2$) vs. subbasis generation (`generateFrom`)*: Because $d$
     is a directed step-count quasimetric, finite-radius balls $B(q, n)$ ($n \ge 2$) are **not** in
     general open sets in $\mathcal{T}$: along a $3$-state directed path $0 \to 1 \to 2$, the ball
     $B(0, 2) = \{0, 1\}$ fails to be open in $\mathcal{T}$ since $1 \in B(0, 2)$ transitions via
     $1 \to 2 \notin B(0, 2)$, so `TopologicalSpace.generateFrom` over $\{B(q, n) \mid n \ge 2\}$
     still differs from $\mathcal{T}$. What lines 908–910 of the paper's proof actually establish
     is that $\mathcal{T}$ coincides identically with the metric-style **neighborhood-containment
     topology** for radii $n \ge 2$ (`ballTopologyGeTwo E`: $O$ is open iff $\forall q \in O,\,
     \exists n \ge 2,\, B(q, n) \subseteq O$), whereas as a topological subbasis
     (`TopologicalSpace.generateFrom`), $\mathcal{T}$ is generated by the infinite-radius reachable
     cones $\{q' \in Q \mid d(q, q') < \top\}$.
- **Lean counterexamples & repaired characterizations**:
  - Counterexamples for $n = 1$ and for finite-radius `TopologicalSpace.generateFrom` ($n \ge 2$),
    including on `coarseEdge` over clopen partitions of compact Cantor space `ℕ → Bool`:
    `Papers.arxiv_2510_05863.exists_cantor_coarseEdge_ball_one_counterexample`,
    `Papers.arxiv_2510_05863.generateFrom_dynamicalBalls_ge_one_eq_bot`,
    `Papers.arxiv_2510_05863.forall_exists_dynamicalBall_ge_one_subset`,
    `Papers.arxiv_2510_05863.exists_ball_one_singleton_counterexample`, and
    `Papers.arxiv_2510_05863.exists_cantor_coarseEdge_ball_ge_two_generateFrom_counterexample` in
    `Papers/arxiv_2510_05863/DynamicalGraph.lean`.
  - Exact neighborhood-containment ($n \ge 2$) and reachable-cone subbasis characterizations:
    `Papers.arxiv_2510_05863.dynamicalTopology_eq_ballTopologyGeTwo` and
    `Papers.arxiv_2510_05863.generateFrom_reachableCones_eq_dynamicalTopology` in
    `Papers/arxiv_2510_05863/DynamicalGraph.lean`.

---

### 5. Section 6 (`main2.tex`, lines 928–958): Characteristic-Observable Pullback Direction and Weighted Transition Normalization in Proposition 2

- **Source location (`arXiv:2510.05863v1`)**: `main2.tex`, Section 6,
  equations on lines 930, 940, 944, and 948, and Proposition 2 with proof (lines 951–957).
- **Source statement**: Along a directed cycle $C = (q_0, q_1, \dots, q_{m-1}, q_0)$ in the
  coarse-grained transition graph $G$, line 930 writes $\mathcal{K}_j \chi_{q_{j-1}} = \lambda_j
  \chi_{q_j}$ on the characteristic observables $\chi_q$ (noting on line 932 that $\lambda_j$ may
  encode *"weighting factors or stochastic structure"*), and lines 942–957 conclude without an
  additional normalization hypothesis that returning to $q_0$ forces $\mathcal{K}_C \chi_{q_0} =
  \chi_{q_0}$ and hence $\prod_{j=1}^m \lambda_j = 1$.
- **Mathematical note**:
  1. Under unweighted deterministic Koopman composition $(\mathcal{K} g)(x) = g(F(x))$, pullback on
     characteristic indicators is contravariant ($\mathcal{K} \chi_{\Omega_q} =
     \chi_{F^{-1}(\Omega_q)}$): on a $3$-cycle $\Omega_0 \to \Omega_1 \to \Omega_2 \to \Omega_0$ of
     pairwise disjoint nonempty clopen regions, $\mathcal{K} \chi_{\Omega_0} = \chi_{\Omega_2}$ is
     supported on $\Omega_2$ rather than $\Omega_1$, so $\mathcal{K} \chi_{\Omega_0} \neq \mu
     \chi_{\Omega_1}$ for every $\mu \in \mathbb{C}$. Instead, the multiplicative cycle relation
     holds for an observable $\varphi$ constant and nonzero on $\Omega_{q_0}$ that scales by
     $\lambda_j$ under `drivenKoopman` / `stateKoopman` across each coarse-grained transition along
     $C$ (for example, a cycle Koopman eigenfunction $\varphi = \sum_{k=0}^{m-1} \omega^k
     \chi_{\Omega_k}$): following a concrete state trajectory $x_0 \in \Omega_{q_0}$ around $C$
     returns to $\Omega_{q_0}$, yielding $\left(\prod_{j=0}^{m-1} \lambda_j\right) \varphi(x_0) =
     \varphi(x_0)$ and hence $\prod_{j=0}^{m-1} \lambda_j = 1$.
  2. If one instead considers arbitrary weighted continuous linear operators $\mathcal{K}_j$
     satisfying $\mathcal{K}_j \chi_{\Omega_j} = \lambda_j \chi_{\Omega_{j+1}}$ along $C$ without
     imposing unitality/conservation around the cycle, then $\prod_j \lambda_j = 1$ need not hold
     (for example, scaling one step operator by $2$ yields $\prod_j \lambda_j = 2 \neq 1$).
- **Lean counterexample & amended statements**:
  - Counterexample on compact Cantor space `ℕ → Bool` partitioned into three nonempty clopen
    cylinders traversed in a $3$-cycle:
    `Papers.arxiv_2510_05863.exists_cantor_threeCycle_prop2_counterexample` in
    `Papers/arxiv_2510_05863/DynamicalGraph.lean`.
  - Repaired coarse-grained cycle eigenvalue product theorems and Cantor-space witnesses:
    `Papers.arxiv_2510_05863.coarseEdge_cycle_eigenvalue_prod_eq_one`,
    `Papers.arxiv_2510_05863.autonomous_coarse_cycle_eigenvalue_pow_eq_one`,
    `Papers.arxiv_2510_05863.cantor_threeCycle_driven_eigenvalue_prod_witness` (with pairwise
    distinct non-unit step factors $2, 3, 1/6$), and
    `Papers.arxiv_2510_05863.cantor_fourCycle_eigenvalue_pow_witness` (with eigenvalue $i$) in
    `Papers/arxiv_2510_05863/DynamicalGraph.lean`.

## Source & Attribution

- **Title**: *Analog and Symbolic Computation through the Koopman Framework*
- **Author(s)**: Francesco Caravelli and Jean-Charles Delvenne
- **Copyright**: Copyright © 2025 Francesco Caravelli and Jean-Charles Delvenne (retained under the
  Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2510.05863 (`arXiv:2510.05863v1`), published in *J. Phys.
  Complex.* **7** 025012 (2026); staged TeX source at `main2.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as
  set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_05863.lean` and
  `Papers/arxiv_2510_05863/*.lean`) and companion documentation (`README.md`) are an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2510.05863v1` by
  translating and formalizing its mathematical definitions, theorems, propositions, corollaries,
  and examples in Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

---

## Mathematical Scope

This formalization covers all definitions, theorems, propositions, corollaries, and concrete
examples in `arXiv:2510.05863v1` (Sections 2–6 of `main2.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero custom axioms, zero imported megatheorems, and zero unproved conjecture hypotheses.
Continuous-time autonomous ODEs (Equation (4), Section 2.1, lines 253–261) appear
only as a brief motivating remark before the paper restricts attention to discrete-time systems
(line 261).

Five statement discrepancies and formalization notes encountered in `arXiv:2510.05863v1` (the sign
condition $\lambda > 1$ vs. $|\lambda| > 1$ in the clopen resolvent-reachability equivalence, a
prefactor typo $\lambda$ vs. $\lambda^{-1}$ in the displayed Neumann expansion inside the proof of
Theorem 1, global invariance of the basin indicator $\chi_{B(\Omega_h)}$ vs. restricted invariance
of $\chi_{\Omega_h}$ in Definition 4, neighborhood containment for radii $n \ge 2$ vs. subbasis
generation and $n = 1$ in Proposition 1, and characteristic-observable pullback direction /
weighted transition normalization in Proposition 2) are documented with compiling Lean
counterexamples and amended statements in `## Formalization Notes`.

---

## Section-to-Module Map

All declarations reside in `namespace Papers.arxiv_2510_05863`.

| Paper Section (`main2.tex`) | Module (`Papers/arxiv_2510_05863/`) | Key Formalized Contents |
|:--- |:--- |:--- |
| Sections 2.1–2.3 & Section 3 (Neumann series, clopen reachability) | `KoopmanBasics.lean` | `koopmanCLM` on $C(X, \mathbb{C})$, operator norm $\le 1$ (`= 1` when nonempty), constant-$1$ eigenfunction, unit-disk spectrum containment, resolvent Neumann series `koopmanResolvent_eq_tsum` with tail bound `norm_koopmanResolvent_sub_partialSum_le`, clopen indicators `clopenIndicator`, reachability equivalences `koopmanResolvent_clopenIndicator_ne_zero_iff` and `clopenIndicator_mul_koopmanResolvent_ne_zero_iff` ($\lambda > 1$), negative-$\lambda$ cancellation counterexample `exists_neg_lambda_reachability_cancellation`, and prefactor witness `exists_neumann_prefactor_discrepancy`. |
| Section 3 (Definitions 1–2, Theorem 1) | `KoopmanHaltingRE.lean` | Pour-El–Richards fast Cauchy approximation `IsFastCauchyFor`, Type-2 computable operators `IsComputableOperator` (Definition 1), `EffectiveObservableAlgebra` with canonical `PaperLib` Banach-space bridges `EffectiveObservableAlgebra.isEffectiveGeneratingSeq` and `EffectiveObservableAlgebra.isComputableOperator_iff_isComputableMap`, `KoopmanHaltingProblem` (Definition 2), and `rePred_koopmanHaltingProblem` (Theorem 1: recursive enumerability of the Koopman Halting Problem). |
| Section 4 (Definition 3, Theorem 2 Part 1, periodic resolvent) | `EquicontinuousDecidable.lean` | `IsEquicontinuousDyn` (Definition 3) and equivalence with `UniformEquicontinuous`/`Equicontinuous`, `IsPiecewiseConstant` and equivalence with `IsLocallyConstant`, cylinder preimage periodicity `exists_iterate_preimage_eq_of_isEquicontinuous`, Koopman iterate periodicity `exists_koopmanCLM_pow_eq_of_isEquicontinuous`, `finiteDimensional_koopmanCyclicSpan` (Theorem 2 Part 1), and closed-form periodic resolvent `koopmanResolvent_eq_periodic_sum`. |
| Sections 2.3, 3 & 4 (Cantor observable algebra) | `CantorObservables.lean` | Gaussian-rational (`ℚ × ℚ`) piecewise-constant observables `cantorObs` on Cantor space `ℕ → Bool`, computable equality/zero/norm/algebra operations, word-cylinder indicator coding, and norm density (`cantorEffectiveAlgebra`). |
| Sections 3 & 4 (Symbolic Koopman computability) | `SymbolicKoopman.lean` | Type-2 computable symbolic maps `IsComputableSymbolicMap` and bidirectional equivalence `isComputableSymbolicMap_iff_isComputableOperator` with `IsComputableOperator cantorObs (koopmanCLM F)`, instantiated on `shiftCantorMap` and `flipAtCantorMap`. |
| Section 4 (Gaussian-rational row reduction) | `GaussianRationalRank.lean` | Exact Gauss–Jordan row reduction over Gaussian rationals $\mathbb{Q}[i]$ (`ℚ × ℚ`) proving `computable_finrank_span_toComplexVec_indexed`. |
| Section 4 (Theorem 2 Part 2 & Decidability of Koopman Halting Problem) | `CantorDecidable.lean` | Algorithmic Koopman period detection `exists_computable_koopman_period`, computable cyclic-subspace dimension `computable_finrank_koopmanCyclicSpan` and `computable_finrank_cyclicSpan_of_isComputableOperator` (Theorem 2 Part 2), decidability `computablePred_koopmanHaltingProblem_of_isEquicontinuous` and `computablePred_koopmanHalting_of_isComputableOperator`, reversible period-$4$ witness `addOneModFourCantorMap` ($4$-dimensional cyclic Koopman subspace), `flipAtCantorMap` corollaries, and `shiftCantorMap` sharpness (`not_finiteDimensional_koopmanCyclicSpan_shiftCantorMap`). |
| Section 5 (Subsections 5.1–5.4, Definition 4, Theorem 3, Corollary 1) | `HaltingEigenspace.lean` | Coarse-grained partitions `IsCoarsePartition`, autonomous and driven Koopman maps `stateKoopman` and `drivenKoopman`, `RealizesDFA` and Section 5 concrete two-state automaton examples, absorbing halting sets `IsAbsorbing` and `IsDrivenAbsorbing`, basins `basin`, global invariance `IsAbsorbing.stateKoopman_basinIndicator` and `IsAbsorbing.koopmanCLM_clopenIndicator_basin` (Theorem 3), Cantor-space counterexample `exists_cantor_absorbing_clopenIndicator_not_eigenfunction`, and eigenvalue-$1$ multiplicity lower bounds `card_le_rank_koopmanEigenspace_one`, `card_le_finrank_koopmanEigenspace_one`, and `card_le_rank_koopmanCLM_eigenspace_one` (Corollary 1). |
| Section 6 (Dynamical distance, Proposition 1, Proposition 2) | `DynamicalGraph.lean` | Coarse-grained transition graph `coarseEdge`, directed walks `HasDirectedPath`, shortest-path quasimetric `dynamicalDist` and open balls `dynamicalBall`, equality `dynamicalTopology_eq_ballTopologyGeTwo` with the radius-$n \ge 2$ neighborhood-containment topology and `generateFrom_reachableCones_eq_dynamicalTopology` with the reachable-cone subbasis (Proposition 1), Cantor-space $n = 1$ and finite-radius `generateFrom` counterexamples `exists_cantor_coarseEdge_ball_one_counterexample` and `exists_cantor_coarseEdge_ball_ge_two_generateFrom_counterexample`, and coarse-grained cycle eigenvalue constraints `coarseEdge_cycle_eigenvalue_prod_eq_one` and `autonomous_coarse_cycle_eigenvalue_pow_eq_one` with Cantor $3$-cycle (`2, 3, 1/6`), Cantor $4$-cycle ($i$), and Proposition 2 counterexample `exists_cantor_threeCycle_prop2_counterexample`. |
