# Formalization of *Compact Schemes for $A^+B$, $A^+AB$ and $AA^+B$* (`arXiv:2511.12855v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Adapted from Marc Stromberg, *Compact Schemes for $A^+B$, $A^+AB$ and $AA^+B$* (`arXiv:2511.12855v2`, `https://arxiv.org/abs/2511.12855`, Copyright © 2025 Marc Stromberg, CC BY 4.0).

### 1. Complex Conjugation Order in Section 1.1, Step 2 (`(1.3)`, `compact.tex` line 197)

- **Source statement**: In Section 1.1, Step 2 (`(1.3)`), the inner-product update computing the lower triangle of $L^* L$ for $0 \le i < r$ and $i \le j < r$ is written as
  $$A_{\rho_j, \gamma_i} \leftarrow \sum_{k=j}^{m-1} A_{\rho_k, \gamma_j} \bar{A}_{\rho_k, \gamma_i}.$$
- **Mathematical discrepancy over $\mathbb{C}$**: Because $(L^* L)_{j, i} = \sum_{k=j}^{m-1} \overline{L_{k, j}} L_{k, i} = \sum_{k=j}^{m-1} \bar{A}_{\rho_k, \gamma_j} A_{\rho_k, \gamma_i}$, placing the conjugate on the second factor instead computes $(L^* L)_{i, j} = \overline{(L^* L)_{j, i}}$. Over $\mathbb{R}$ the two expressions coincide, whereas over $\mathbb{C}$ the stored subdiagonal entries are conjugated, causing the subsequent `Algorithm HFS` solve (which expects the lower triangle of a Hermitian positive-definite matrix) to solve $(L^* L)^T D = C$ instead of $(L^* L) D = C$.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2511_12855.exists_complex_verbatim_step2_counterexample` (`PseudoinverseScheme.lean`) constructs an explicit $2 \times 2$ complex matrix $A \in \mathbb{C}^{2 \times 2}$ on which the verbatim update `pinvStep2Verbatim` differs from `(Lᴴ * L) 1 0`.
  - `Papers.arxiv_2511_12855.pinvStep2` (`PseudoinverseScheme.lean`) places the conjugate on the first factor ($\sum_{k=j}^{m-1} \bar{A}_{\rho_k, \gamma_j} A_{\rho_k, \gamma_i}$), agrees identically with `pinvStep2Verbatim` over $\mathbb{R}$ (`pinvStep2Verbatim_real_eq`), and yields the exact identity `compactPinvMul rowNorm A₀ B = A₀.pinv * B` over every `[RCLike 𝕜]` (`compactPinvMul_eq_pinv_mul`).

### 2. Unpermuted Column Index in Appendix A Complex Fine Pivot Test (`(A21)`, `compact.tex` lines 554 & 556)

- **Source statement**: In Appendix A ("Note on machine arithmetic", `(A21)`), the fine nonzeroness test for the complex elimination step at column $\ell$ sums over $0 \le k < r$ using the unpermuted column index $k$ in the first factor:
  $$|\mathcal{R}_{\rho_i, k}|(|\mathcal{R}_{\rho_k, \ell}| + |\mathcal{I}_{\rho_k, \ell}|) \quad \text{and} \quad |\mathcal{I}_{\rho_i, k}|(|\mathcal{R}_{\rho_k, \ell}| + |\mathcal{I}_{\rho_k, \ell}|).$$
- **Note**: In Algorithm A.1 (`(A3)`), the $k$-th elimination term multiplies $A_{\rho_i, \gamma_k}$ by $A_{\rho_k, \ell}$, where $\gamma_k$ is the $k$-th pivot column rather than $k$. When $\gamma_k \ne k$, the entry $A_{\rho_i, k}$ is an already-eliminated non-pivot column entry (zero in exact arithmetic), so a sum indexed by $k$ can certify nonzeroness when the computed floating-point entry actually vanished in exact arithmetic.
- **Formalized counterexample & repair**:
  - `Papers.arxiv_2511_12855.exists_verbatim_complex_fine_counterexample` (`MachineArithmetic.lean`) constructs an explicit $2 \times 3$ complex matrix reachable via Algorithm A.1 (`luRunSteps`) at outer column $\ell = 2$ with $r = 1 \le i = 1$ and $\gamma_0 = 1 < \ell$ for which the unpermuted sum vanishes while the true elimination error bound is nonzero, causing the verbatim test to accept even though the exact Schur-complement entry is zero.
  - `Papers.arxiv_2511_12855.complex_fine_method_ne_zero` (`MachineArithmetic.lean`) uses the pivot-column indices $\gamma_k$ (`|\mathcal{R}_{\rho_i, \gamma_k}|` and `|\mathcal{I}_{\rho_i, \gamma_k}|`) and proves exact nonzeroness of the complex Schur-complement entry with the exact $\phi(2r+1)$ multiplier (and `complex_coarse_method_implies_fine` / `complex_coarse_method_ne_zero` use the exact $\phi(2\kappa+1)$ multiplier).

## Source & Attribution

- **Title**: *Compact Schemes for $A^+B$, $A^+AB$ and $AA^+B$*
- **Author(s)**: Marc Stromberg
- **Copyright**: Copyright © 2025 Marc Stromberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12855 (`arXiv:2511.12855v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algorithms, lemmas, theorems, examples, and proofs in Marc Stromberg, *Compact Schemes for $A^+B$, $A^+AB$ and $AA^+B$* (`arXiv:2511.12855v2`, `compact.tex`) over an arbitrary scalar field `{𝕜 : Type*} [RCLike 𝕜]` (covering both $\mathbb{R}$ and $\mathbb{C}$) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two localized mathematical issues in the source preprint over $\mathbb{C}$ (complex conjugation order in Section 1.1 Step 2 `(1.3)` and unpermuted column index $k$ vs. $\gamma_k$ in Appendix A `(A21)`) are documented with explicit counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

- [`HermitianSolver.lean`](Papers/arxiv_2511_12855/HermitianSolver.lean) — In-place Hermitian $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization and forward/diagonal/back substitution (`Algorithm HFS`, lower-triangular and upper-triangular variants, uniqueness/correctness `(L D L*)⁻¹`, and a complex non-vacuity witness).
- [`LUFactorization.lean`](Papers/arxiv_2511_12855/LUFactorization.lean) — Sequential state machine (`LUState`, `luInitState`, `luStep`, `luRunSteps`, `luFactor`), canonical $\ell_\infty$ and $\ell_2$ row norms, single-assignment theorem, lower-trapezoidal and row-echelon factor extraction (`luLower`, `luUpper`), and single-step $(PA) = (LU)$ equations.
- [`LURankDecomposition.lean`](Papers/arxiv_2511_12855/LURankDecomposition.lean) — Appendix A Lemmas A.1 and A.2 (`luFirstPivotCol`, `lu_step_properties`, `lu_partial_mul_eq`), Theorem 1.1 ($PA = LU$ rank decomposition with `rank(L) = rank(U) = rank(A)`), and MacDuffee's Moore–Penrose pseudoinverse and orthogonal-projector identities ($A^+$, $A^+A$, $AA^+$, and right-unit invariance).
- [`PseudoinverseScheme.lean`](Papers/arxiv_2511_12855/PseudoinverseScheme.lean) — Section 1.1 six-step compact in-place scheme for $A^+ B$ (`pinvStep1`–`pinvStep6`, `compactPinvMul`), together with the verbatim complex Step 2 counterexample (`exists_complex_verbatim_step2_counterexample`) and repaired complex proof (`compactPinvMul_eq_pinv_mul`).
- [`ProjectorSchemes.lean`](Papers/arxiv_2511_12855/ProjectorSchemes.lean) — Section 1.2 compact in-place scheme for $A^+ A B$ (`pinvSelfPrep`, `pinvSelfApply`, `compactPinvSelfMul`) and Section 1.3 normalized compact in-place scheme for $A A^+ B$ (`selfPinvPrep`, `selfPinvApply`, `compactSelfPinvMul`).
- [`BinadeDotBounds.lean`](Papers/arxiv_2511_12855/BinadeDotBounds.lean) — Order-independent Jeannerod–Rump IEEE-754 binade inner-product error bound `(A16)` (`BinadeDotTree`, `evalBinadeDotTree`, `flBinadeDot`, `jeannerod_rump_binade_dot_bound`) and Higham `flDot` bridge (`flBinadeDot_eq_flDot`, `flBinadeDot_higham_bound`).
- [`MachineArithmetic.lean`](Papers/arxiv_2511_12855/MachineArithmetic.lean) — Appendix A ("Note on machine arithmetic") simple threshold acceptance, nonzeroness criteria, real/complex fine and coarse pivot tests, and the verbatim `(A21)` complex counterexample (`exists_verbatim_complex_fine_counterexample`).
- [`BenchmarkExample.lean`](Papers/arxiv_2511_12855/BenchmarkExample.lean) — Section 2 concrete $5 \times 7$ rank-4 matrix example over $\mathbb{R}$ (`benchmarkMatrixA`, exact $PA = LU$ factors, exact rational $A^+$, and verification of all three compact schemes) and a complex rank-2 witness over $\mathbb{C}$.

## Source-to-Lean Correspondence

| Source Reference (`compact.tex`) | Lean Declaration(s) in `Papers.arxiv_2511_12855` |
|---|---|
| Section 1, Theorem 1.1 | `exists_lu_rank_decomposition`, `permMatrix_mul_eq_luLower_mul_luUpper`, `pinv_eq_of_perm_lu`, `luFactor_pinv_eq` |
| Section 1.1, Steps 1–6 `(1.1)`–`(1.11)` | `pinvStep1`–`pinvStep6`, `compactPinvMul`, `compactPinvMul_eq_pinv_mul`, `exists_complex_verbatim_step2_counterexample` |
| Section 1.1, `Algorithm HFS` | `hfsFactor`, `hfsSolve`, `hfs`, `hfsLower_mul_hfsDiag_mul_conjTranspose`, `hfs_eq_inv_mul` |
| Section 1.2, Algorithm $A^+AB$, `(1.12)`–`(1.16)` | `pinvSelfPrep`, `pinvSelfApply`, `compactPinvSelfMul`, `compactPinvSelfMul_eq_pinv_mul_self_mul` |
| Section 1.3, Algorithm $AA^+B$, `(1.17)`–`(1.27)` | `selfPinvPrep`, `selfPinvApply`, `compactSelfPinvMul`, `compactSelfPinvMul_eq_self_mul_pinv_mul`, `upperHfsFactor`, `upperHfsSolve` |
| Section 2, $5 \times 7$ rank-4 Example | `benchmarkMatrixA`, `benchmarkPerm_mul_benchmarkMatrixA_eq`, `benchmarkMatrixA_pinv_eq`, `benchmark_compactPinvMul_id`, `benchmark_compactPinvSelfMul_pinv`, `benchmark_compactSelfPinvMul_self` |
| Appendix A, Algorithm A.1 | `LUState`, `luInitState`, `luStep`, `luRunSteps`, `luFactor`, `luRunSteps_single_assignment` |
| Appendix A, Lemma A.1 | `luFirstPivotCol`, `luFirstPivotCol_spec`, `lu_step_properties` |
| Appendix A, Lemma A.2 | `lu_partial_mul_eq` |
| Appendix A, Machine Arithmetic `(A16)`–`(A23)` | `simplePivotAccepted`, `jeannerod_rump_binade_dot_bound`, `dot_ne_zero_of_fl_gt`, `real_fine_method_ne_zero`, `complex_fine_method_ne_zero`, `exists_verbatim_complex_fine_counterexample`, `real_coarse_method_implies_fine`, `real_coarse_method_ne_zero`, `complex_coarse_method_implies_fine`, `complex_coarse_method_ne_zero` |
