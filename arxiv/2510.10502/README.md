# Exact Deflation for Accurate SVD Computation of Nonnegative Bidiagonal Products of Arbitrary Rank (`arXiv:2510.10502v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rong Huang and Jungong Xue's paper on exact zero-singular-value deflation, submatrix representation extraction, and high-relative-accuracy floating-point singular value computation for nonnegative bidiagonal matrix products of arbitrary rank.

## Source & Attribution

- **Title**: *Exact deflation for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank*
- **Author(s)**: Rong Huang, Jungong Xue
- **Copyright**: Copyright © 2025 Rong Huang, Jungong Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10502 (`arXiv:2510.10502v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version formalized**: `arXiv:2510.10502v1` (`JOMP-FinalVersion.tex`, submitted 2025-10-12).
- **Mathematical coverage**:
  - Elementary and rectangular bidiagonal factors, nonnegative bidiagonal products `BidiagProd`, condensed representations `BDRep`, and Cauchy–Binet minor/rank preservation (`Defs.lean`, `BDRep.lean`).
  - Zero-row/column updating and downdating, subtraction-free passing-through operations (`pt1`, `pt2`, `pt3`, and lower-past-lower dual), elementary range updates, and arbitrary submatrix representation extraction (`Algorithm 1`) and product condensation (`UpdateDowndate.lean`, `PassThrough.lean`, `ElemUppUpdate.lean`, `ElemUpdate.lean`, `Extraction.lean`, `SubmatrixProduct.lean`).
  - Structured matrices with consecutive repeated nodes (`eq:bfs`, rectangular Cauchy, Vandermonde, Cauchy–Vandermonde, and Bernstein–Vandermonde matrices) and their nonnegative bidiagonal chains (`StructuredMatrices.lean`).
  - Zero-row/column revealing permutations, Givens orthogonal QR reduction (`eq:q1`), zero-column chasing, exact direct and periodic deflation (`Algorithm 2`), and bidiagonal SVD assembly (`ZeroRevealAndQR.lean`, `GivensElim.lean`, `ChaseZeroCol.lean`, `BidiagonalSVD.lean`, `DeflationCore.lean`, `ZeroScansBD.lean`, `DirectDeflation.lean`, `PeriodicDeflation.lean`).
  - Subtraction-free relative floating-point rounding model, minor and singular-value perturbation bounds, floating-point `Algorithm 1`, `Algorithm 2`, and `Algorithm 3` (`overallSVDFL`), **Theorem 1** (`overallSVDFL_accuracy`, exact zero deflation `rBar = P.eval.rank` and relative error bound `SVRelApprox (9032 * C) μ` — where Stage 2 `bidiagSingularValuesFL` implements floating-point Demmel–Kahan Golub–Kahan tridiagonal $L D L^T$ inertia bisection achieving the explicit $32 \bar{r}^2 \mu / (1 - 32 \bar{r}^2 \mu)$ bound corresponding to `DLASQ1` in lines 903–904 without extra axioms), arbitrary submatrix and repeated-node structured product accuracy theorems, joint rank-deficient non-vacuity witness (`overallSVDFL_nonvacuous_witness`), and the mathematical node setups and cubic singular-value identities of Section 5 Examples 5.1–5.4 (`RoundingModel.lean` through `AccuracyTheorem.lean`).
  - *Section 5 numerical tables*: The empirical MATLAB/Mathematica floating-point comparison tables in Section 5 (`exp1.1`–`exp1.4`, including the random matrix experiment `exp1.4`) report benchmark execution timings and numeric errors rather than mathematical theorems; the underlying structured-matrix setups, nonnegativity, repeated-node factorizations, cubic singular-value identities, and accuracy guarantees are formalized in `AccuracyTheorem.lean`.
- **Source statement discrepancies**: Three minor statement discrepancies in `arXiv:2510.10502v1` are documented alongside compiling formal counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

Root re-export umbrella: `Papers/arxiv_2510_10502.lean` (`Papers.arxiv_2510_10502`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Elementary lower/upper bidiagonal matrices, `rectId`, `rangeProdAsc`/`rangeProdDesc`, `elemRowDel`/`elemColDel`, `deleteRow`/`deleteCol`, and `Matrix.rectDiagMatrix` bidiagonal lemmas |
| `BDRep.lean` | Rectangular `BidiagFactor`, `BidiagProd`, `chainMatProd`, condensed `BDRep` normal form, and `BDRep.transpose` |
| `UpdateDowndate.lean` | Zero-row/column append (`dr2`) and downdate (`dr`) operations on `BDRep` |
| `PassThrough.lean` | Subtraction-free passing-through `pt1`, `pt2`, `pt3`, lower-past-lower dual, and `\ref{pt1}` tiebreak witness |
| `ElemUppUpdate.lean` | Left/right upper-bidiagonal updates on `BDRep` |
| `ElemUpdate.lean` | Left/right lower-bidiagonal and general elementary bidiagonal updates on `BDRep` |
| `StructuredMatrices.lean` | `BidiagChain`, consecutive repeated-node expansions (`eq:bfs`), Cauchy/Vandermonde/Cauchy–Vandermonde/Bernstein–Vandermonde matrices |
| `SubmatrixProduct.lean` | `rowDelChain`, `colDelChain`, `deleteSubmatrixBidiagProd`, multi-index submatrix extraction, and Section 2.2 subscript witness |
| `Extraction.lean` | Exact Algorithm 1 submatrix extraction (`extractSubmatrixBD`) and `BidiagProd` condensation |
| `CompoundPerturbation.lean` | Rectangular total nonnegativity (`Matrix.IsTotallyNonnegRect`) bridges, Cauchy–Binet minor perturbation, rank preservation, and Koev's singular-value relative bound |
| `ZeroRevealAndQR.lean` | First-row/column zero detection (`p1`), `cycleToEndPerm`, zero-row/column elimination, orthogonal Givens QR building blocks |
| `GivensElim.lean` | Subtraction-free Givens reduction (`eq:q1`), left/right orthogonal zero-entry elimination steps |
| `ChaseZeroCol.lean` | `deflateStageMatrix`, planar reflection zero-column chasing (`chaseZeroCol`), Algorithm 2 counterexample witnesses |
| `BidiagonalSVD.lean` | Block-padded full SVD assembly (`padTopLeftOrthog`, `assembleDeflatedFullSVD`), Sylvester inertia, floating-point Golub–Kahan tridiagonal $L D L^T$ inertia bisection (`bidiagSingularValuesFL`), and `singularValues_mul_transpose_mul_self` |
| `DeflationCore.lean` | Exact peeling invariant, step budget, and single-step active block reduction |
| `ZeroScansBD.lean` | Exact backward scans deleting zero rows and columns in `BDRep` and chasing coupled trailing zero columns |
| `DirectDeflation.lean` | Section 4.1 direct deflation (`r = min n₀ n_K`) and full-rank bidiagonal extraction |
| `PeriodicDeflation.lean` | `minDimCutIndex`, Section 4.2 two-factor periodic deflation (`Algorithm 2`), and exact Section 4.3 `overallSVD` |
| `RoundingModel.lean` | Subtraction-free floating-point rounding tape `RoundEnv`, `FloatingPoint.{flAdd, flMul}` helpers, `flMulUnit`/`flDiv`/`flSqrt`, `stepRelBound`, `RelApprox`, and `PosScale` |
| `PassThroughFL.lean` | `BDRep.SameSign`, `BDRep.PosScaled`, row scaling/resizing (`scaleLastRowFL`/`takeRowsFL`/`resizeRowsFL`), and floating-point `pt1` passing-through sweeps |
| `PassThroughUULLFL.lean` | Floating-point `pt3` (`UU`) and dual (`LL`) passing-through minor error bounds |
| `UpperUpdateFL.lean` | Floating-point `pt2` and left/right upper-bidiagonal `BDRep` update bounds |
| `LowerUpdateFL.lean` | Floating-point left/right lower-bidiagonal `BDRep` update bounds |
| `RangeUpdatesFL.lean` | Floating-point range elementary updates and `BDRep` minor-perturbation propagation |
| `ExtractionFL.lean` | Floating-point Algorithm 1 submatrix extraction (`eq:rk2`, `eq:er2`) |
| `GivensChaseFL.lean` | `SVRelApprox`, `deflateStageMatrix` minor/orthogonal lifting, floating-point Givens QR (`eq:q1`), and tree-scaled `chaseZeroColFL` perturbation bounds |
| `FactorCondenseFL.lean` | Floating-point initial product condensation (`eq:rk1`, `eq:er1`) |
| `OrthogElimFL.lean` | Floating-point `absorbColElimRightBDFL` (`eq:rk3`, `eq:er3`) and `leftOrthogElimColBDFL` (`eq:rk4`, `eq:er4`) |
| `ZeroScansFL.lean` | Floating-point backward zero-row/column scans with minor and singular-value bounds |
| `RightOrthogElimFL.lean` | Floating-point right-side orthogonal row elimination (`rightOrthogElimRowAfterSecondBDFL`, `eq:rk6`, `eq:er6`) |
| `TwoFactorDeflationFL.lean` | Floating-point two-factor deflation loop (`twoFactorDeflateFL`, `c_defl = 9000`) and `periodicDeflateFL` |
| `AccuracyTheorem.lean` | Floating-point Algorithm 3 (`overallSVDFL`), **Theorem 1** (`overallSVDFL_accuracy`), submatrix/structured accuracy, non-vacuity witness, and Section 5 setups |

## Formalization Notes

All references below refer to the compiled LaTeX source `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`, submitted 2025-10-12).

### 1. Section 2.2: Column-deletion subscript in submatrix bidiagonal products (lines 331 and 335)

- **Source statement**: For $\alpha = (\alpha_i) \in Q_{k, n}$ and $\beta = (\beta_i) \in Q_{l, m}$, Section 2.2 writes the column-deletion product on the right of $A(\alpha \mid \beta)$ as
  $$\prod_{l}^{i=1} \mathcal{L}_{\beta_i : m - k + i - 1},$$
  using the row-deletion count $k$ instead of the column-deletion count $l$.
- **Discrepancy**: Whenever $k \neq l$, at $i = 1$ the factor $\mathcal{L}_{\beta_1 : m - k}$ has row dimension $m - k + 1 \neq m$, so the right-hand product is not conformally composable with an $n \times m$ matrix $A$. Replacing $m - k + i - 1$ by $m - l + i - 1$ gives factors of dimension $(m - l + i) \times (m - l + i - 1)$, matching column deletion from $m$ down to $m - l$.
- **Formal counterexample**: [`submatrix_col_del_subscript_mismatch_fin_three`](Papers/arxiv_2510_10502/SubmatrixProduct.lean) exhibits $n = m = 3$, $k = 0$, $l = 1$, $i = 1$, $\beta = (\text{col } 1)$ over `ℚ`, proving $m - k + i = 4 \neq m$ whereas the repaired index $m - l + i = 3 = m$ makes `(colDelChain β ℚ).eval : Matrix (Fin 3) (Fin 2) ℚ` satisfy `(rowDelChain α ℚ).eval * A * (colDelChain β ℚ).eval = deleteSubmatrix α β A` for all $A \in \mathbb{Q}^{3 \times 3}$.
- **Repair**: Formalized in `colDelChain`, `deleteSubmatrixBidiagProd`, and `deleteSubmatrixBidiagProd_evalCast` (`SubmatrixProduct.lean`).

### 2. Section 3 `\ref{pt1}`: Tiebreak branch at $w_i = 0$ and $y_i = 0$ (line 430)

- **Source statement**: In the upper-past-lower passing-through recurrence `(\ref{pt1})` (lines 427–431) applied to $U_{1:n} L_{1:n} = \bar{L}_{1:n} \bar{U}_{1:n}$, when $w_i = z_i + x_i y_i = 0$, the middle branch tests $w_i = 0 \land y_i = 0$ and outputs $\bar{x}'_i = 0$, $\bar{y}'_i = 1$, $x'_i = \bar{y}_{i+1} x_i$, $y'_i = 0$.
- **Discrepancy**: When `(\ref{pt1})` is applied inside Algorithm 1 / elementary updates to pass an upper bidiagonal factor past `BDRep.lowerFactor k` (whose trailing or off-support diagonal entries are normalized to $1$), having $w_i = 0$ with $x_i = y_i = 0$ (for example at the last index $i = n$ when $\bar{y}_n = 0$ and $x_n = y_n = 0$) satisfies $w_i = 0 \land y_i = 0$, so the printed tiebreak outputs $\bar{x}'_i = 0$ where a `BDRep.lowerFactor` entry must equal $1$. Branching instead on $w_i = 0 \land x_i = 0$ keeps $(\bar{x}'_i, x'_i) = (1, 0)$ whenever $x_i = 0$ (which holds automatically outside the active support of $L_k$) and places the zero into $\bar{y}'_i = 0$, preserving `BDRep.lowerFactor k` and forwarding the zero to the diagonal factor. Note that Appendix A (line 1241) invokes this branch under the matrix equality $U L = \bar{L} \bar{U}$, which holds algebraically for both tiebreaks, whereas structural preservation of `BDRep.lowerFactor` requires the $x_i = 0$ test.
- **Formal counterexample**: [`pt1_paper_tiebreak_not_mem_lowerFactor_range`](Papers/arxiv_2510_10502/PassThrough.lean) constructs $3 \times 3$ nonnegative inputs $U = \mathrm{diag}(1, 1, 0)$ and `B = BDRep.identity 3 ℚ` (satisfying `B.IsNonneg`, `B.IsUnitNormalized`, and `B.HasNonzeroDiagPrefix`), proving that the `w_2 = 0 ∧ y_2 = 0` branch sets `xBarPaper 2 = 0` so `bilow 3 0 3 xBarPaper x ≠ B'.lowerFactor 2` for every `B' : BDRep 3 3 ℚ`, while `passThroughUL` satisfies `bilow 3 0 3 out.xBar out.x = B.lowerFactor 2` and `out.yBar 2 = 0`.
- **Repair**: Formalized in `passThroughUL` (`PassThrough.lean`) and `passThroughULFL` (`PassThroughFL.lean`).

### 3. Section 4.2 (`\ref{biform}`, lines 745–747) and Algorithm 2 (`\ref{a5}`, lines 812–826): Zero trailing columns or all-zero trailing rows with nonzero `(t - 1, t)` superdiagonal coupling

- **Source statement**: In the induction step of Section 4.2 (lines 745–747) and lines 812–818, 826 of Algorithm 2, after eliminating row $t$ of the upper active block for $t \ge 2$, any vanishing entry $\bar{g}^{(z)}_{t, j} = 0$ ($j > t$) is handled by permuting and deleting column $j - 1$ directly (as $A_z := A_z[: \mid j - 1)$), and termination returns the leading block $\mathrm{diag}(A_2 A_1, 0)$ in `\eqref{biform}`.
- **Discrepancy**: Because the already-deflated superdiagonal entry $e_{t-1} = g^{(z)}_{t-1, t}$ may be nonzero at step $t \ge 2$:
  1. When $j = t + 1$ (column $t$ in 0-based indexing, i.e. the first column of the active trailing block) vanishes in the trailing block while $e_{t-1} \neq 0$, permuting column $t$ past a later column moves $e_{t-1}$ out of the `(t - 1, t)` superdiagonal position (breaking bidiagonality of `\eqref{biform}`), while deleting column $t$ discards $e_{t-1}$ and changes the singular values.
  2. Similarly, when all remaining trailing rows vanish while $e_{t-1} \neq 0$, stopping without an orthogonal sweep leaves $e_{t-1}$ in position `(t - 1, t)` outside the leading `rank × rank` diagonal/bidiagonal block $\bar{B}$ of `\eqref{biform}`.
  Both situations require chasing the zero column leftward/upward by planar orthogonal transformations on columns `0 .. t` (`chaseZeroCol`) to absorb $e_{t-1}$ into the $(t-1)$th diagonal entry before permuting/deleting the resulting zero column or terminating.
- **Formal counterexamples**:
  - [`alg2_unchased_col_perm_counterexample_fin_three`](Papers/arxiv_2510_10502/ChaseZeroCol.lean) constructs a nonnegative $2$-factor product `P : BidiagProd 2 (fun _ ↦ 3) ℝ` with `P.eval = [[1, 1, 0], [0, 0, 1], [0, 0, 0]]`, rank $2$, and $\sigma_0(P) = \sqrt{2}$, proving that swapping columns $1$ and $2$ without chasing produces `(P.eval * Q) 0 2 = 1` (`¬ IsUpperBidiagonal`), deleting column $1$ drops $\sigma_0$ to $1 \neq \sqrt{2}$, whereas `chaseZeroCol` followed by the swap gives `V ∈ orthogonalGroup (Fin 3) ℝ` with `P.eval * V = diagonal ![√2, 1, 0]`.
  - [`alg2_trailing_zero_row_coupling_counterexample_fin_two`](Papers/arxiv_2510_10502/ChaseZeroCol.lean) constructs a nonnegative $2$-factor product `P : BidiagProd 2 (fun _ ↦ 2) ℝ` with `P.eval = [[1, 1], [0, 0]]`, rank $1$, and $\sigma_0(P) = \sqrt{2}$, showing that `P.eval 0 1 = 1 ≠ 0` remains outside the $1 \times 1$ leading block without chasing, whereas `chaseZeroCol` produces `V ∈ orthogonalGroup (Fin 2) ℝ` with `P.eval * V = diagonal ![√2, 0]`.
- **Repair**: Formalized in `chaseZeroCol` (`ChaseZeroCol.lean`), `ZeroScansBD.lean`, `DirectDeflation.lean`, `PeriodicDeflation.lean`, `GivensChaseFL.lean`, `ZeroScansFL.lean`, and `TwoFactorDeflationFL.lean`.
