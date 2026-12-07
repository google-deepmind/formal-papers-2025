# Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, algorithms, and theorems in
Vladislav Trifonov, Ekaterina Muravleva, and Ivan Oseledets, *Message-Passing GNNs Fail to
Approximate Sparse Triangular Factorizations* (`arXiv:2502.01397v3`, Transactions on Machine Learning
Research, 2026).

## Formalization Notes

All main theorems, recurrences, and algorithmic constructions in Vladislav Trifonov, Ekaterina Muravleva, and Ivan Oseledets, *Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations* (`arXiv:2502.01397v3`, `main.tex`, Transactions on Machine Learning Research, 2026), are mathematically sound. Four minor notational typos in the compiled TeX text and intermediate display formulas are documented below:

1. **Subdiagonal index range typo (`main.tex:166`, Proof of Theorem 2.1 in Section 2.1)**:
   - **Printed text**: `$L_{i, i-1} = 1, i = 2$.`
   - **Note**: Missing range `i = 2, \ldots, n` matching `L_{ii} = \frac{1}{i}, i = 1, \ldots, n` on the preceding line and the tridiagonal entries `A_{i+1, i} = \frac{1}{i}, i = 1, \ldots, n-1` on line 167.
   - **Formalization**: `unpertBidiagFactor_apply_subdiag` in `Papers/arxiv_2502_01397/TridiagonalCholesky.lean` defines `L_{k+1, k} = 1` for all `k : Fin n`.

2. **Subdiagonal Cholesky update numerator (`main.tex:172`, Proof of Theorem 2.1 in Section 2.1)**:
   - **Printed formula**:
     $$L'_{i, i-1} = \frac{L_{i, i-1}}{L'_{i-1, i-1}} = \frac{\frac{1}{i-1}}{L'_{i-1, i-1}}.$$
   - **Note**: In the paper's unperturbed factor `L`, `L_{i, i-1} = 1` whereas `A_{i, i-1} = L_{i, i-1} L_{i-1, i-1} = \frac{1}{i-1}` (line 167). Substituting the printed middle expression `L_{i, i-1} / L'_{i-1, i-1}` at `i = 3` (`n = 3`, 1-based indexing, i.e., `2, 1` in `Fin 3`) gives `1 / L'_{2,2}` instead of `(1/2) / L'_{2,2}`.
   - **Concrete counterexample (`n = 3`, `errata_subdiag_update_counterexample`)**: For `A' = A + e₁ e₁ᵀ` (`pertTridiagMatrix 2`), `d₁ = 2`, `d₂ = 1 + 1/4 - 1/2 = 3/4`, so `L'_{2,2} = \sqrt{3/4}` and `L'_{3,2} = \frac{1/2}{\sqrt{3/4}} \neq \frac{L_{3,2}}{L'_{2,2}} = \frac{1}{\sqrt{3/4}}`.
   - **Formalization**: `pertBidiagFactor_apply_subdiag` and `errata_subdiag_update_counterexample` in `Papers/arxiv_2502_01397/TridiagonalCholesky.lean` use `L'_{i, i-1} = A_{i, i-1} / L'_{i-1, i-1} = \frac{1}{(i-1) L'_{i-1, i-1}}`.

3. **Diagonal Cholesky update subtrahend (`main.tex:174`, Proof of Theorem 2.1 in Section 2.1)**:
   - **Printed formula**:
     $$L'_{i, i} = \sqrt{A_{i, i} - \left( L_{i, i-1}\right)^2 }.$$
   - **Note**: Missing prime on `L'_{i, i-1}` inside the square root. Using the unperturbed `(L_{i, i-1})^2 = 1` at `i = 2` (`n = 2`, 1-based indexing, i.e., `(1, 1)` in `Fin 2`) gives `\sqrt{(1 + 1/4) - 1} = 1/2`, whereas the recurrence immediately following on line 175 (`d_i = 1 + 1/i^2 - 1/(d_{i-1} (i-1)^2)`) uses `(L'_{i, i-1})^2`.
   - **Concrete counterexample (`n = 2`, `errata_diag_update_counterexample`)**: For `pertTridiagMatrix 1`, `A'_{2,2} = 5/4` and `(L'_{2,1})^2 = 1/2`, so `L'_{2,2} = \sqrt{5/4 - 1/2} = \sqrt{3/4} \neq 1/2 = \sqrt{A'_{2,2} - (L_{2,1})^2}`.
   - **Formalization**: `pertDiagSqSeq_succ`, `pertBidiagFactor_apply_self`, and `errata_diag_update_counterexample` in `Papers/arxiv_2502_01397/TridiagonalCholesky.lean` use `L'_{i, i} = \sqrt{A'_{i, i} - (L'_{i, i-1})^2}`.

4. **Triangular orientation of rank-1 semiseparable inverse (`main.tex:335`, Section 5.1)**:
   - **Printed formula**: `L^{-1}_{i,j} = u_i v_j` for `i \leq j`.
   - **Note**: The inequality `i \leq j` specifies an upper-triangular rank-1 semiseparable matrix (whose inverse `L` is upper bidiagonal), whereas Sections 2–4 take `L` to be lower bidiagonal (for which `L^{-1}_{i,j} = u_i v_j` holds on the lower triangle `j \leq i`).
   - **Concrete counterexample (`n = 2`, `errata_semiseparable_orientation_counterexample`)**: If `L` is lower bidiagonal with `L_{1,1} = L_{2,2} = 1`, `L_{2,1} = 1`, and `L_{1,2} = 0`, then `L^{-1}_{1,2} = 0` and `L^{-1}_{2,1} = -1`, so `L^{-1}` is lower-triangular rank-1 semiseparable (`j \leq i`) rather than upper-triangular rank-1 semiseparable (`i \leq j`).
   - **Formalization**: `Papers/arxiv_2502_01397/SemiseparableBidiagonal.lean` formalizes both orientations (`upperBidiagonal_inv_isUpperRankOneSemiseparable` / `upperRankOneSemiseparable_inv_isUpperBidiagonal` for `i \leq j` and `lowerBidiagonal_inv_isLowerRankOneSemiseparable` / `lowerRankOneSemiseparable_inv_isLowerBidiagonal` for `j \leq i`) alongside `errata_semiseparable_orientation_counterexample`.

## Source & Attribution

- **Title**: *Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations*
- **Author(s)**: Vladislav Trifonov, Ekaterina Muravleva, Ivan Oseledets
- **Copyright**: Copyright © 2026 Vladislav Trifonov, Ekaterina Muravleva, Ivan Oseledets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01397 (`arXiv:2502.01397v3`); Transactions on Machine Learning Research, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical theorems, lemmas, and constructions in the compiled source (`main.tex`, `arXiv:2502.01397v3`, Transactions on Machine Learning Research, 2026) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Empirical neural-network training curves and SuiteSparse benchmark timings in Sections 5.2, 6.3, and Appendices A–B are experimental evaluations rather than mathematical theorems.

## Module Map

- **`Papers/arxiv_2502_01397.lean`**: umbrella module re-exporting all five formalization modules under namespace `Papers.arxiv_2502_01397`.
- **`Papers/arxiv_2502_01397/TridiagonalCholesky.lean`** (Section 2.1, Theorem 2.1, `main.tex:116–178`):
  - `cholesky_isLowerBidiagonal_of_isTridiagonal`: any tridiagonal symmetric positive definite matrix has a lower bidiagonal Cholesky factor.
  - `poissonTridiagPosDef`, `cholesky_poissonTridiag_isLowerBidiagonal`: 1D discrete Dirichlet Laplacian matrix (`Matrix.poissonTridiag`) packaged as `TauCeti.PosDefMatrix` with lower bidiagonal Cholesky factor.
  - `unpertBidiagFactor`, `unpertTridiagMatrix`, `cholesky_unpertTridiagMatrix`: the explicit unperturbed family `L_{ii} = 1 / i`, `L_{i+1,i} = 1`, and `A = L Lᵀ`.
  - `pertTridiagMatrix`, `pertDiagSqSeq`, `tendsto_pertDiagSqSeq`, `pertBidiagFactor`, `cholesky_pertTridiagMatrix`: single-entry perturbation `A' = A + e₁ e₁ᵀ` and exact perturbed bidiagonal Cholesky factor whose diagonal squares satisfy `d₁ = 2`, `dᵢ = 1 + 1/i² - 1/(d_{i-1}(i-1)²) → 1`.
  - `nonlocal_bidiagonal_cholesky_perturbation`: proves `L' - L` has nonzero entries across the entire bidiagonal support and `L'_{ii} - L_{ii} → 1`.
  - `errata_subdiag_update_counterexample`, `errata_diag_update_counterexample`: compiling counterexamples verifying the formalization notes in `main.tex:172, 174`.
- **`Papers/arxiv_2502_01397/SemiseparableBidiagonal.lean`** (Section 5.1, `main.tex:333–335`):
  - `upperRankOneSemiseparable`, `IsUpperRankOneSemiseparable`, `lowerRankOneSemiseparable`, `IsLowerRankOneSemiseparable`: rank-1 semiseparable triangular matrices `M_{ij} = uᵢ vⱼ`.
  - `upperRankOneSemiseparable_inv_isUpperBidiagonal`, `upperBidiagonal_inv_isUpperRankOneSemiseparable`, `lowerRankOneSemiseparable_inv_isLowerBidiagonal`, `lowerBidiagonal_inv_isLowerRankOneSemiseparable`: bidirectional characterization of nonsingular bidiagonal matrices and rank-1 semiseparable inverses.
  - `errata_semiseparable_orientation_counterexample`: compiling counterexample verifying the `i ≤ j` vs `j ≤ i` orientation discrepancy (`main.tex:335`).
- **`Papers/arxiv_2502_01397/KCondition.lean`** (Sections 3 and 4.1, `main.tex:180–249, 267–269`):
  - `kConditionNumber`, `one_le_kConditionNumber`, `kConditionNumber_eq_one_iff`, `kConditionNumber_smul`, `kConditionNumber_conj_smul`: Kaporin K-condition number `K(A) = ((1/n) Tr(A)) / (det A)^{1/n}` (Eq. (3)), AM-GM lower bound `K(A) ≥ 1`, equality characterization `K(A) = 1 ↔ ∃ c > 0, A = c • 1`, and scalar/congruence invariance.
  - `logKConditionObj`, `log_kConditionNumber_conj_eq`: logarithmic objective decomposition `Φ(X) = log((1/n) Tr(Xᵀ B X)) - (2/n) ∑ᵢ log |Xᵢᵢ| - (1/n) log det B`.
  - `trace_inv_mul_single_eq_of_isLowerTriangular`, `hasDerivAt_logKConditionObj_line`: trace-inverse formula for lower triangular `X` and directional gradient formula `(2 / Tr(Xᵀ B X)) Tr(Ψᵀ B X) - (2 / n) Tr(X⁻¹ Ψ)`.
- **`Papers/arxiv_2502_01397/KOptimalPreconditioner.lean`** (Section 4 and Algorithm 1, `main.tex:199–311`):
  - `LowerTriangularSparsity`, `bidiagSparsity`, `IsSupportedOn`, `isSupportedOn_iff_mem_sparsitySubmodule`: sparsity patterns bridged to `Matrix.sparsitySubmodule` and `Matrix.lowerTriangularSparsity`.
  - `trace_conj_eq_sum_colPrincipalSubmatrix`, `gram_basis_trace_eq`: column block-diagonal decoupling `Tr(Lᵀ B L) = ∑ⱼ zⱼᵀ B_{sⱼ, sⱼ} zⱼ` and Gram-matrix block formula `C_{(i,j), (i',j')} = δ_{j,j'} B_{i,i'}`.
  - `kOptimalPreconditioner`, `kOptimalPreconditioner_isGlobalMin`, `kOptimalPreconditioner_isGlobalMin_posDiag`, `kOptimalPreconditioner_fin_three_witness`: Algorithm 1 (Construction of K-optimal preconditioner), global optimality of `L*` over all lower triangular matrices supported on `S` with nonzero diagonal entries (unique up to column sign flips and positive scalar multiples, and unique up to positive scalar multiples when `Lⱼⱼ > 0`), and a `Fin 3` witness.
- **`Papers/arxiv_2502_01397/MessagePassingLocality.lean`** (Sections 2, 6.1–6.2, `main.tex:103–124, 370–406`):
  - `MessagePassingGNN`, `MessagePassingGNN.receptiveField_locality`, `messagePassingMLP`, `messagePassingMLP_witness`: `t`-hop receptive-field locality of Encoder–Processor–Decoder message-passing Graph Networks over `G.closedBallFinset` without global updates, plus a concrete `MessagePassingMLP` witness.
  - `MessagePassingGNN.pathGraph_indistinguishable`, `messagePassingGNN_cannot_track_cholesky_perturbation`: over `SimpleGraph.pathGraph (n + 1)`, any `T`-layer message-passing GNN outputs identical diagonal predictions at all `k > T` on `unpertTridiagMatrix (n + 1)` and `pertTridiagMatrix n`, whereas their bidiagonal Cholesky factors differ strictly at every index.
  - `matrixCosineSim`, `matrixCosineSim_smul_right_pos`, `scaledPreconditioner_inv_mul`: positive scale invariance of Frobenius cosine similarity (`Matrix.Norms.Frobenius` / `InnerProductGeometry.angle`) and the scaled preconditioner identity `((α L)(α L)ᵀ)⁻¹ A = (1 / α²) (L Lᵀ)⁻¹ A`.
