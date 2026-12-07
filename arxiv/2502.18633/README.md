# Formalization of `arXiv:2502.18633`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An NEPv Approach for Feature Selection via Orthogonal OCCA with the `(2,1)`-norm Regularization* (`arXiv:2502.18633`, submitted February 25, 2025) by Li Wang, Lei-Hong Zhang, and Ren-Cang Li.

## Formalization Notes

The following three minor statement discrepancies were noted in `OLSRL21V2.tex` (`arXiv:2502.18633`, February 25, 2025) during formalization. Each item is accompanied by a verified counterexample and a repaired formal statement.

### 1. Sign of the Optimal Intercept Vector in Section 1 (`eq:opt-OLSR`)

- **Location**: `OLSRL21V2.tex`, Section 1, line 319 (following Equation `(1.1)`, `eq:opt-OLSR`).
- **Source statement**: Minimizing `‖(Pᵀ X + b 1_pᵀ) - Y‖_F^2` over `b ∈ ℝ^k` is stated to yield `b = (Pᵀ X - Y) · (1/p) 1_p`.
- **Note**: Expanding `(Pᵀ X + b 1_pᵀ - Y) 1_p = 0` gives `p b + (Pᵀ X - Y) 1_p = 0`, so the minimizer is `b = -(1/p)(Pᵀ X - Y) 1_p` (with a minus sign). The subsequent centered objective `‖Pᵀ X C_p - Y C_p‖_F^2` in `(1.2)` (`eq:opt-OLSR-no-intercept`) uses the correct sign.
- **Formalization**: `Papers.arxiv_2502_18633.olsrObj_eq_olsrCenteredObj_add` and `Papers.arxiv_2502_18633.olsrObj_eq_olsrCenteredObj_at_optIntercept` in `Papers/arxiv-2502.18633/ModelEquivalence.lean`.

### 2. Nonvanishing Scaling Ratio `h(P) ≠ 0` in Theorems 3.2 and 3.4

- **Location**: `OLSRL21V2.tex`, Section 3.1, Theorem 3.2 (`thm:H(P)-eligibility`, lines 725–730) and Section 3.2, Theorem 3.4 (`thm:H(P)-eligibility-eps`, lines 867–871).
- **Source statement**: For `P ∈ 𝕆^{n × k}`, `P` is a KKT point if and only if `P` solves the NEPv (`H(P) P = P Ω` or `H_{ε₀}(P) P = P Ω` with symmetric `Ω`) and `Dᵀ P` is symmetric.
- **Note**: The fundamental identities `(3.6)` and `(3.12)` state `H(P) P - ℋ(P) = P (2 h(P) Dᵀ P)` and `H_{ε₀}(P) P - ℋ_{ε₀}(P) = P (2 h(P) Dᵀ P)`, where `h(P) = tr(Pᵀ D) / tr(Pᵀ A P)`. While the backward implication (`NEPv + Dᵀ P symmetric ⇒ KKT`) holds unconditionally, the forward implication (`KKT ⇒ Dᵀ P symmetric`) requires `h(P) ≠ 0`: when `tr(Pᵀ D) = 0` (so `h(P) = 0`), every KKT point automatically solves the NEPv with `Ω = Λ` even if `Dᵀ P` is not symmetric.
- **Counterexample and formalization**: For `n = k = 2`, `α = 1`, `ε₀ = 1`, `A = I_2`, `D = [[0, 1], [-1, 0]]`, and `P = I_2`, all standing assumptions (`A ⪰ 0`, `rank(A) > n - k`, `P ∈ 𝕆^{2 × 2}`) hold, `h(P) = 0`, and `P` is both an unperturbed and a perturbed KKT point, whereas `Dᵀ P = Dᵀ` is skew-symmetric and not symmetric (`Papers.arxiv_2502_18633.eligibility_zero_scaling_counterexample`). Under the explicit hypothesis `h(P) ≠ 0` (and symmetry of `A`), both equivalences hold (`isKKTPoint_iff_isNEPvSolution_and_isSymm` and `isKKTPointEps_iff_isNEPvSolutionEps_and_isSymm` in `Papers/arxiv-2502.18633/RowNormAndEligibility.lean`).

### 3. Sign Symmetry of Global Maximizers in Theorem 3.5(b)

- **Location**: `OLSRL21V2.tex`, Section 3.2, Theorem 3.5(b) (`thm:main-NEPv-cvx-eps`, lines 890–893).
- **Source statement**: If `P_* ∈ 𝕆^{n × k}` is a global maximizer of `f_{ε₀}` on `𝕆^{n × k}`, then `P_* ∈ ℙ = {P ∈ 𝕆^{n × k} : Pᵀ D ⪰ 0}`, `P_*` solves the perturbed NEPv `H_{ε₀}(P_*) P_* = P_* Ω_*`, and the eigenvalues of `Ω_*` are the `k` largest eigenvalues of `H_{ε₀}(P_*)`.
- **Note**: Because `f_{ε₀}(-P) = f_{ε₀}(P)` depends on `Pᵀ D` only through `(tr(Pᵀ D))^2`, if `P_*` is a global maximizer with `tr(P_*ᵀ D) > 0`, then `-P_*` is also a global maximizer on `𝕆^{n × k}` with `tr((-P_*)ᵀ D) = -tr(P_*ᵀ D) < 0`, so `(-P_*)ᵀ D` cannot be positive semidefinite and `-P_* ∉ ℙ`.
- **Counterexample and formalization**: For `n = k = 1`, `A = 1`, `D = 1`, `α = 1`, and `ε₀ = 1`, `f_{ε₀}(P) = 1 - √2` identically on `𝕆^{1 × 1} = {±1}`, so `P_* = -1` is a global maximizer with `P_*ᵀ D = -1 ⋡ 0` (`Papers.arxiv_2502_18633.maximizer_occa21EpsObj_not_mem_psdCrossSet_counterexample`). Rotating any global maximizer `P_*` by an orthogonal polar factor `Q` of `P_*ᵀ D` produces a global maximizer `P_* Q ∈ ℙ` (`maximizer_occa21EpsObj_mul_polarFactor_mem_psdCrossSet`), any global maximizer satisfying `0 ≤ tr(P_*ᵀ D)` lies in `ℙ` (`maximizer_occa21EpsObj_mem_psdCrossSet_of_trace_nonneg`), and the NEPv and top-`k` eigenvalue properties hold unconditionally for every global maximizer `P_*` (`maximizer_occa21EpsObj_nepv_and_eig` in `Papers/arxiv-2502.18633/NEPvMonotonicity.lean`).

## Source & Attribution

- **Title**: *An NEPv Approach for Feature Selection via Orthogonal OCCA with the (2,1)-norm Regularization*
- **Author(s)**: Li Wang, Lei-Hong Zhang, Ren-Cang Li
- **Copyright**: Copyright © 2025 Li Wang, Lei-Hong Zhang, Ren-Cang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18633v1 (`arXiv:2502.18633v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, reformulations, theorems, algorithms, and theoretical remarks from Sections 1–3 of `OLSRL21V2.tex` (`arXiv:2502.18633`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable matrix analysis prerequisite** (`PaperLib.Analysis.Matrix.StiefelTraceOptimization`): contraction–PSD trace bound `tr(M S) ≤ tr(S)` for `‖M‖ ≤ 1` and `S ⪰ 0`, strict positivity `tr(Pᵀ A P) > 0` on `𝕆^{n × k}` when `A ⪰ 0` and `rank(A) > n - k`, and the Ky Fan maximum principle characterizing `max_{P ∈ 𝕆^{n × k}} tr(Pᵀ H P)` and its maximizers.
- **Model equivalences and PEB-FS analysis** (`Papers.arxiv_2502_18633.ModelEquivalence`): exact intercept elimination for OLSR, equivalence of OLSR-OS and OCCA (and their `(2,1)`-regularized versions) via the optimal scaling ratio `h(P) = tr(Pᵀ D) / tr(Pᵀ A P)`, scale invariance of OCCA, the Section 2.2 augmented trace identity together with an explicit `2 × 1` counterexample showing that the SVD update in PEB-FS can strictly increase the objective, and convexity / supporting gradient inequalities for `ϕ` and `ϕ_{ε₀}`.
- **Row-norm lower bounds and NEPv–KKT eligibility** (`Papers.arxiv_2502_18633.RowNormAndEligibility`): Theorem 3.1 lower-bounding the `k` largest row norms of `P ∈ 𝕆^{n × k}` by `√((k - j)/(n - j)) ≥ 1 / √(n - k + 1)`, NEPv–gradient matrix identities, and Theorems 3.2 and 3.4 characterizing KKT points via NEPv solutions and symmetry of `Dᵀ P` under the nonvanishing scaling condition `h(P) ≠ 0` (with a `2 × 2` counterexample when `h(P) = 0`).
- **NEPv monotonic ascent and global maximizers** (`Papers.arxiv_2502_18633.NEPvMonotonicity`): existence of orthogonal polar factors via thin SVD, strict trace inequality `tr(C) < ‖C‖_{tr}` when `C ⋡ 0`, Theorems 3.3 and 3.5(a) establishing `f(P̃) ≥ f(P) + η/2` and `f_{ε₀}(P̃) ≥ f_{ε₀}(P) + η/2`, and Theorem 3.5(b) characterizing global maximizers of `f_{ε₀}` (with polar rotation into `ℙ` and a `1 × 1` counterexample when `tr(P_*ᵀ D) < 0`).
- **Practical NEPv stopping criterion and Algorithm 1** (`Papers.arxiv_2502_18633.SCFAlgorithm`): row-norm average bound, Stiefel Riemannian gradient `ℛ(P)`, Frobenius bound showing `ε_{KKT}(P) ∈ [0, 1]` and its zero-characterization, and monotonic convergence of the SCF NEPv iteration (Algorithm 1).
- **LOCG subspace acceleration and Algorithm 2** (`Papers.arxiv_2502_18633.LOCGAcceleration`): orthonormal subspace extension, reduced subspace projection identities, reduced eligibility and ascent, monotonic ascent of the LOCG-accelerated iteration (Algorithm 2), and Remark 3.1 matrix-product reuse and adaptive inner stopping tolerance.

Section 4 reports empirical classification accuracy and timing benchmarks on image and text datasets and is outside the scope of formal proof.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2502.18633.lean` | Top-level module importing all paper formalization files |
| `Papers/arxiv-2502.18633/Defs.lean` | Matrix definitions, objectives (`olsrObj`, `occa21Obj`, `occa21EpsObj`), gradients, NEPv operators, KKT/NEPv predicates, and LOCG operators |
| `Papers/arxiv-2502.18633/ModelEquivalence.lean` | Centering/scatter PSD, intercept elimination, OLSR-OS/OCCA equivalence, PEB-FS counterexample, and convexity of `ϕ`, `ϕ_{ε₀}` |
| `Papers/arxiv-2502.18633/RowNormAndEligibility.lean` | Theorem 3.1 row-norm lower bounds, NEPv–gradient identities, and Theorems 3.2 & 3.4 eligibility equivalences |
| `Papers/arxiv-2502.18633/NEPvMonotonicity.lean` | Polar factor properties, Theorems 3.3 & 3.5(a) monotonic ascent, and Theorem 3.5(b) global maximizer characterization |
| `Papers/arxiv-2502.18633/SCFAlgorithm.lean` | KKT residual bounds (`ε_{KKT}(P) ∈ [0, 1]`) and Algorithm 1 (SCF NEPv) monotonicity & convergence |
| `Papers/arxiv-2502.18633/LOCGAcceleration.lean` | LOCG subspace reduction, Algorithm 2 (LOCG-accelerated NEPv) monotonicity, and Remark 3.1 properties |
