# Formalization of *Expected First Return Times for Random Walks on Bounded Grids* (`arXiv:2505.00641v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four minor mathematical discrepancies identified while formalizing Nan An, *"Expected First Return Times for Random Walks on Bounded Grids"* (`arXiv:2505.00641v2`, `main.tex`), together with the repaired Lean statements and machine-checked counterexample witnesses in [`ErrataWitnesses.lean`](Papers/arxiv_2505_00641/ErrataWitnesses.lean).

---

### 1. Irreducibility of `Q` at Cut Vertices (`main.tex`, line 127)

- **Source statement**: In Section 2, immediately following the specialization to simple random walks on a connected graph `G`, the proof sketch notes that the submatrix `Q` obtained by deleting row and column `o` is irreducible.
- **Note**: When `o` is a cut vertex of a connected graph `G`, deleting `o` disconnects `G \ {o}`, so `Q` is reducible (potentially even zero). What holds unconditionally for every vertex `o` of a connected nontrivial finite graph `G` is that every state `x ≠ o` has a directed walk in `U.supportDigraph` reaching `o`, which suffices for `Matrix.perronRoot (waitingRoomQ U o) < 1`.
- **Formalization & Counterexample**:
  - Amended results: `waitingRoomQ_properties` and `perronRoot_waitingRoomQ_lt_one` in [`WaitingRoom.lean`](Papers/arxiv_2505_00641/WaitingRoom.lean).
  - Counterexample witness: `pathGraph_three_connected_and_waitingRoomQ_not_isIrreducible` in [`ErrataWitnesses.lean`](Papers/arxiv_2505_00641/ErrataWitnesses.lean) (`SimpleGraph.pathGraph 3` is connected, while `waitingRoomQ` at the middle vertex `o = 1` is the zero `2 × 2` matrix and is not irreducible).

---

### 2. Strict Row-Sum Inequality in the Substochastic Spectral-Radius Lemma (`main.tex`, lines 130–167)

- **Source statement**: Section 2 states that if `Q` is an irreducible nonnegative matrix with every row sum at most `1`, then its spectral radius is strictly less than `1`.
- **Note**: Allowing all row sums to equal `1` permits irreducible row-stochastic matrices, whose Perron–Frobenius eigenvalue is `1`. The conclusion `ρ(Q) < 1` requires at least one row sum to be strictly less than `1` (`Matrix.IsStrictlyRowSubstochastic`).
- **Formalization & Counterexample**:
  - Amended results: `perronRoot_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible` and `spectralRadius_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible` in [`WaitingRoom.lean`](Papers/arxiv_2505_00641/WaitingRoom.lean).
  - Counterexample witness: `completeConsensus_two_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2505_00641/ErrataWitnesses.lean) (`Matrix.completeConsensus (Fin 2)` has entries `1/2`, is irreducible with row sums `≤ 1`, and satisfies `Matrix.perronRoot A = 1`).

---

### 3. Initial-Step Contribution in Theorem 2.6 (`main.tex`, lines 228–264)

- **Source statement**: Theorem 2.6 writes the expected first return time to `o` as
  $$E = U_{o,o} + \sum_{k=1}^\infty k (s^k)_l = U_{o,o} + s N^2 (s')^T,$$
  where `N = (I - Q)⁻¹`.
- **Note**: A path that leaves `o` on step `1`, spends `k - 1` transitions inside `V \ {o}` (`k ≥ 1`), and returns to `o` on step `k + 1` has total return time `k + 1` rather than `k` (equivalently, `(M^k)_{a,l} = (Q^{k-1} R)_{a,0}` corresponds to a `(k + 1)`-step excursion from `o`). Summing `(k + 1) s Q^{k-1} (s')^T` over `k ≥ 1` yields
  $$E = U_{o,o} + \sum_{k=1}^\infty (k + 1) s Q^{k-1} (s')^T = U_{o,o} + s N (s')^T + s N^2 (s')^T = 1 + s N^2 (s')^T,$$
  since `U_{o,o} + s N (s')^T = ∑_{k=1}^\infty f_k = 1`.
- **Formalization & Counterexample**:
  - Amended results: `expectedFirstReturnTime_eq_one_add_quad` and `expectedFirstReturnTime_eq_diag_add_series_add_quad` in [`ReturnTimeFormula.lean`](Papers/arxiv_2505_00641/ReturnTimeFormula.lean).
  - Counterexample witness: `periodicGridWalk_one_two_unshifted_mismatch` in [`ErrataWitnesses.lean`](Papers/arxiv_2505_00641/ErrataWitnesses.lean) (on the `1 × 2` periodic grid `![2]`, `expectedFirstReturnTime U o = 2`, whereas `U o o + (s ᵥ* N^2) ⬝ᵥ s' = 0 + 1 = 1`).

---

### 4. Boundary Return Times for Stay-Still and Reflecting Grids (`main.tex`, lines 284–300)

- **Source statement**: For a bounded grid `{0, ..., n₁ - 1} × ⋯ × {0, ..., n_d - 1}`, the Proposition in Section 3 states:
  1. Case (2) (stay-still boundary): expected return time is `n₁ ⋯ n_d` at internal points, `1/4 + n₁ ⋯ n_d` on the boundary, and `1/2 + n₁ ⋯ n_d` on corners.
  2. Case (3) (reflecting boundary): expected return time is `(n₁ - 1) ⋯ (n_d - 1)` at internal points, `2 (n₁ - 1) ⋯ (n_d - 1)` at edge points, and `4 (n₁ - 1) ⋯ (n_d - 1)` at corner points.
- **Note**:
  1. In Case (2), canceling out-of-bounds steps by staying in place preserves symmetry of the transition matrix (`Uᵀ = U`), so `U` is doubly stochastic and the uniform distribution is stationary. Consequently, by Kac's lemma (`expectedFirstReturnTime_eq_card_of_transpose_eq`), the expected first return time equals `n₁ ⋯ n_d` at **all** grid vertices, including boundary and corner vertices.
  2. In Case (3), the stationary weight of a vertex `x` is `(1/2)^{b(x)}` where `b(x)` is the number of boundary coordinates of `x` (`x_i ∈ {0, n_i - 1}`), so the expected first return time in arbitrary dimension `d` is `2^{b(o)} ∏_{i=1}^d (n_i - 1)`. The factors `1, 2, 4` given in the proposition correspond specifically to `d = 2` (`b(o) ∈ {0, 1, 2}`).
- **Formalization & Counterexample**:
  - Amended results: `expectedFirstReturnTime_stayStillGridWalk`, `expectedFirstReturnTime_reflectingGridWalk`, and `expectedFirstReturnTime_reflectingGridWalk_two_{interior,edge,corner}` in [`BoundedGrids.lean`](Papers/arxiv_2505_00641/BoundedGrids.lean).
  - Counterexample witness: `stayStillGridWalk_one_two_boundary_witness` in [`ErrataWitnesses.lean`](Papers/arxiv_2505_00641/ErrataWitnesses.lean) (on the `1 × 2` stay-still grid `![2]` at boundary vertex `o = 0`, `expectedFirstReturnTime = 2`).

## Source & Attribution

- **Title**: *Expected First Return Times for Random Walks on Bounded Grids*
- **Author(s)**: Nan An
- **Copyright**: Copyright © 2025 Nan An (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00641 (`arXiv:2505.00641`, formalized version `arXiv:2505.00641v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, constructions, lemmas, propositions, and theorems in `main.tex` (`arXiv:2505.00641v2`), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All declarations are isolated inside `namespace Papers.arxiv_2505_00641` and built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Matrix.rowStochastic`, `Matrix.IsRowSubstochastic`, `Matrix.IsStrictlyRowSubstochastic`, `Matrix.perronRoot`, `SimpleGraph.srwMatrix`, `ProbabilityTheory.Kernel.transitionKernelOfMatrix`, `ProbabilityTheory.Kernel.pathLaw`, `hittingAfter`, and `ProbabilityTheory.Kernel.meanReturnTime`).

Where the source preprint contains slight omissions in hypotheses or boundary constants, the formalization proves the exact amended statements and supplies machine-checked counterexample witnesses on the original unamended statements (see `## Formalization Notes`).

## Module Layout

- [`Papers/arxiv_2505_00641.lean`](Papers/arxiv_2505_00641/): Root umbrella importing and re-exporting all four formalization modules.
- [`WaitingRoom.lean`](Papers/arxiv_2505_00641/WaitingRoom.lean): Section 2 waiting-room augmentation `M`, substochastic restriction `Q`, exit row `s`, entrance column `s'`, flattening bijection onto `Fin (card V + 1)`, Perron root `< 1` criteria, specialization to connected finite simple graphs (`G.srwMatrix`), block-matrix powers `M^k`, and Neumann series `∑' k, Q^k = (1 - Q)⁻¹` and `∑' k, (k + 1) • Q^k = (1 - Q)⁻²`.
- [`ReturnTimeFormula.lean`](Papers/arxiv_2505_00641/ReturnTimeFormula.lean): Section 2 first-return step distribution `firstReturnProb U o k`, measure-theoretic equivalence between `ENNReal.ofReal (expectedFirstReturnTime U o)` and `(transitionKernelOfMatrix U).meanReturnTime o`, the repaired return-time formula `E = 1 + (s ᵥ* N^2) ⬝ᵥ s'`, and Kac-type left-invariant / symmetric corollaries.
- [`BoundedGrids.lean`](Papers/arxiv_2505_00641/BoundedGrids.lean): Section 3 nearest-neighbor random walks on `d`-dimensional discrete rectangular boxes `GridBox n = ∀ i : Fin d, Fin (n i)` (`0 < d`) under periodic (torus), stay-still wall, and reflecting boundary conditions.
- [`ErrataWitnesses.lean`](Papers/arxiv_2505_00641/ErrataWitnesses.lean): Machine-checked counterexample witnesses documenting the four items in `## Formalization Notes`.

## Source-to-Lean Correspondence (`arXiv:2505.00641v2`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2505_00641` | Summary |
|:--- |:--- |:--- |
| Sec. 2 (`ll. 65–107`): Waiting-room augmentation `M`, blocks `Q, R, 0, T`, vectors `s, s'` | `waitingRoomQ`, `waitingRoomR`, `waitingRoomT`, `waitingRoomMatrix`, `waitingRoomOutRow`, `waitingRoomInCol`, `waitingRoomMatrix_mem_rowStochastic`, `waitingRoomMatrix_reindex_flat` | Splits `o` into departure state `l` and absorbing waiting room `b`, proving row-stochasticity and block reindexing. |
| Sec. 2, Prop. 2.2 (`ll. 113–128`): Graph specialization `U = D⁻¹ A` and `Q` properties | `srwMatrix_mem_rowStochastic`, `isIrreducible_srwMatrix`, `waitingRoomR_srwMatrix_apply_zero`, `waitingRoomQ_properties`, `perronRoot_waitingRoomQ_lt_one` | Specializes `U` to `SimpleGraph.srwMatrix` on a connected nontrivial finite graph; proves `Q` is substochastic with Perron root `< 1` (see `## Formalization Notes` Item 1 regarding cut vertices). |
| Sec. 2, Lemma 2.3 (`ll. 130–167`): Spectral radius `< 1` for irreducible substochastic matrices | `perronRoot_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible`, `spectralRadius_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible` | Proves `perronRoot A < 1` and complex `spectralRadius < 1` when `A` is irreducible and strictly row-substochastic (`∃ i, ∑ j, A i j < 1`; see `## Formalization Notes` Item 2). |
| Sec. 2, Prop. 2.4 (`ll. 169–199`): Block-matrix powers `M^k` | `waitingRoomMatrix_pow`, `waitingRoomMatrix_pow_inl_inr_zero` | Proves the block-power identity for `M^k` (`1 ≤ k`) and extracts the absorption column `(M ^ (k + 1)) (.inl a) (.inr 0) = (Q ^ k * R) a 0`. |
| Sec. 2, Prop. 2.5 (`ll. 201–226`): Neumann series for `(1 - Q)⁻¹` and `(1 - Q)⁻²` | `summable_pow_of_perronRoot_lt_one`, `tsum_pow_of_perronRoot_lt_one`, `summable_succ_nsmul_pow_of_perronRoot_lt_one`, `hasSum_succ_nsmul_pow_of_perronRoot_lt_one`, `tsum_succ_nsmul_pow_of_perronRoot_lt_one`, `tsum_pow_and_succ_nsmul_pow_of_spectralRadius_lt_one` | Establishes convergence and exact sums `∑' k, Q^k = (1 - Q)⁻¹` and `∑' k, (k + 1) • Q^k = (1 - Q)⁻²`. |
| Sec. 2, Theorem 2.6 (`ll. 228–264`): Expected first return time formula | `firstReturnProb`, `firstReturnProb_add_two_eq_quadratic`, `ofReal_expectedFirstReturnTime_eq_meanReturnTime`, `expectedFirstReturnTime_eq_one_add_quad`, `expectedFirstReturnTime_eq_one_add_quad_transpose`, `expectedFirstReturnTime_eq_diag_add_series_add_quad`, `expectedFirstReturnTime_eq_sum_div_of_vecMul_eq`, `expectedFirstReturnTime_eq_card_of_transpose_eq` | Proves `E = 1 + (s ᵥ* N^2) ⬝ᵥ s' = U o o + (s ᵥ* N) ⬝ᵥ s' + (s ᵥ* N^2) ⬝ᵥ s'` (including the initial step from `o`; see `## Formalization Notes` Item 3) and derives Kac-type corollaries. |
| Sec. 3, Prop. 3.1 (`ll. 268–300`), Case (1): Periodic torus grid | `periodicStep1D`, `periodicGridWalk`, `periodicGridWalk_transpose`, `expectedFirstReturnTime_periodicGridWalk` | Proves `E = ∏ i, (n i : ℝ)` at every vertex `o` on the `d`-dimensional periodic grid (`0 < d`). |
| Sec. 3, Prop. 3.1 (`ll. 268–300`), Case (2): Stay-still wall grid | `stayStillStep1D`, `stayStillGridWalk`, `stayStillGridWalk_transpose`, `expectedFirstReturnTime_stayStillGridWalk` | Proves `E = ∏ i, (n i : ℝ)` at all vertices (including boundary and corner vertices; see `## Formalization Notes` Item 4). |
| Sec. 3, Prop. 3.1 (`ll. 268–300`), Case (3): Reflecting boundary grid | `reflectStep1D`, `reflectingGridWalk`, `boundaryCoordCount`, `reflectWeight`, `expectedFirstReturnTime_reflectingGridWalk`, `expectedFirstReturnTime_reflectingGridWalk_two_{interior,edge,corner}` | Proves `E = 2 ^ boundaryCoordCount n o * ∏ i, ((n i : ℝ) - 1)` for `∀ i, 2 ≤ n i`, specializing to `1, 2, 4` times `(n 0 - 1)(n 1 - 1)` in `d = 2`. |
