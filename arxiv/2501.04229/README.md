# Formalization of `arXiv:2501.04229`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Jifeng Ge and Juan Zhang
- **Title**: *Three-Precision Iterative Refinement with Parameter Regularization and Prediction for Solving Large Sparse Linear Systems*
- **Source**: `arXiv:2501.04229v5` (`math.NA`, 2025-03-21 e-print staged at `docsiamart.tex`)
- **Modules**: `Papers.arxiv_2501_04229.*` (`Papers/arxiv_2501_04229/`)
- **Axiom Profile**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero imported megatheorems and zero open-conjecture hypotheses

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Jifeng Ge and Juan Zhang, *Three-Precision Iterative Refinement with Parameter Regularization and Prediction for Solving Large Sparse Linear Systems*, `arXiv:2501.04229v5` (2025-03-21 e-print staged at `docsiamart.tex`). Each item cites the exact compiled source locations and lines in `docsiamart.tex`, explains the mathematical discrepancy in understated terms, points to compiling Lean counterexamples on canonical `Matrix` / `EuclideanSpace` carriers, and identifies the amended theorem proved in this formalization.

---

### Note 1: Omitted Accretive-Splitting Hypothesis in the Restated GADI Convergence Theorem (Theorem 2.1)

- **Location**: `docsiamart.tex`, Section 2.1, Theorem 2.1 (`lines 425–445`).
- **Note**: When restating the GADI convergence theorem of Jiang, Su, and Zhang (*SIAM J. Sci. Comput.* 44(4):A1960–A1988, 2022), Theorem 2.1 (`lines 425–445`) assumes only `A = M + N` with `M, N ∈ ℂ^{n × n}`, `α > 0`, and `ω ∈ [0, 2)`, omitting the hypothesis from Jiang et al. that `M` and `N` are accretive (positive-semidefinite Hermitian parts `M + M^* ≥ 0`, `N + N^* ≥ 0`) with at least one strictly accretive (`> 0`). Without this condition, `αI + M` or `αI + N` can be singular, and even when `A`, `αI + M`, and `αI + N` are all nonsingular, `ρ(T(α, ω))` can exceed `1` so the GADI iteration diverges.
- **Lean Counterexamples (`GadiConvergence.lean`)**:
  - `Papers.arxiv_2501_04229.exists_not_isUnit_gadiH_of_arbitrary_splitting`: on `Matrix (Fin 2) (Fin 2) 𝕜`, `M = -I`, `N = 2I`, `A = I` (`IsUnit A`), and `α = 1 > 0` give `gadiH M 1 = 0`, which is singular.
  - `Papers.arxiv_2501_04229.exists_divergent_gadi_of_arbitrary_splitting` (over `ℂ`) and `Papers.arxiv_2501_04229.exists_divergent_gadi_of_arbitrary_splitting_real` (over `ℝ`): `M = -3I`, `N = 4I`, `A = I`, `α = 1`, and `ω = 1 ∈ [0, 2)` have `A`, `gadiH M 1 = -2I`, and `gadiS N 1 = 5I` all nonsingular, yet `T(1, 1) = (11/10) I` has spectral radius `11/10 > 1` and the GADI iterates fail to converge.
- **Amended Statements (`GadiConvergence.lean`)**:
  - `Papers.arxiv_2501_04229.l2_opNorm_gadiS_mul_gadiIterMatrix_mul_inv_lt_one`, `Papers.arxiv_2501_04229.tendsto_gadiIterMatrix_pow_nhds_zero`, `Papers.arxiv_2501_04229.tendsto_gadiStep_iterate`, `Papers.arxiv_2501_04229.tendsto_gadiStep_iterate_of_mulVec_eq`, `Papers.arxiv_2501_04229.spectralRadius_gadiIterMatrix_lt_one`, and `Papers.arxiv_2501_04229.spectralRadius_map_gadiIterMatrix_lt_one` prove nonsingularity, `ρ(T(α, ω)) < 1`, and global convergence under `(M.IsStrictlyAccretive ∧ N.IsAccretive) ∨ (M.IsAccretive ∧ N.IsStrictlyAccretive)`, `0 < α`, and `0 ≤ ω < 2`.

---

### Note 2: Perturbation Normalization, Constant Mismatch, and Matrix-Symbol Typo in Lemmas 2.2 and 2.5

- **Location**: `docsiamart.tex`, Section 2.2, Lemma 2.2 (`lines 524–529` and `566–575`); Section 2.3, Lemma 2.5 (`lines 808–823`).
- **Note**:
  1. Lines 525 and 528 normalize the backward errors `G_k` and `F_k` of solving `H z_k = r_k` and `S y_k = (2 - ω)α z_k` against `‖M‖` and `‖N‖` (`‖G_k‖ ≤ ϕ(n) u_r ‖M‖`, `‖F_k‖ ≤ φ(n) u_r ‖N‖`) rather than the actual linear-system coefficient matrices `H = αI + M` and `S = αI + N`. Because `‖N‖` can be much larger than `‖S‖` when `N` has negative eigenvalues, `ϕ(n) κ(S) u_r < 1/2` does not prevent `S + F_k` from being singular.
  2. In Lemma 2.2, line 567 and the denominator of line 572 use `ϕ(n)` whereas the numerator of line 571 uses `φ(n)`. When `ϕ(n) < φ(n)` and `‖F_k‖ ≤ φ(n) u_r ‖S‖`, the hypothesis `ϕ(n) κ(S) u_r < 1/2` ensures neither `‖J_k‖ < 1` nor `‖J_k‖ ≤ φ(n) κ(S) u_r / (1 - ϕ(n) κ(S) u_r)`.
  3. In Lemma 2.5, line 809 prints `(H + F_k)` is nonsingular in place of `(S + F_k)` (whereas line 813 writes `(S + F_k)⁻¹ = S⁻¹(I + P_k)` under `μ(n) κ(S) u_r < 1/2`), and line 819 writes `≤ 1` whereas line 880 uses the strict bound `‖P_k‖ < 1`.
- **Lean Counterexamples (`PerturbationBounds.lean`)**:
  - `Papers.arxiv_2501_04229.exists_singular_add_of_norm_le_N`: on `Matrix (Fin 2) (Fin 2) ℝ`, `α = 1`, `N = -(9/10)I`, `S = αI + N = (1/10)I`, `F = -(1/10)I`, `φ = 1`, and `u_r = 1/4` satisfy `IsUnit S`, `‖F‖ ≤ φ u_r ‖N‖`, and `φ κ₂(S) u_r = 1/4 < 1/2`, yet `S + F = 0` is singular.
  - `Papers.arxiv_2501_04229.exists_inv_add_J_norm_ge_one_of_mismatch`: on `Matrix (Fin 2) (Fin 2) ℝ`, `S = I`, `F = -(3/4)I`, `ϕ = 1`, `φ = 3`, and `u_r = 1/4` satisfy `ϕ κ₂(S) u_r = 1/4 < 1/2` and `‖F‖ ≤ φ u_r ‖S‖`, yet `(S + F)⁻¹ = (I + J) S⁻¹` forces `‖J‖ = 3 > 1` and `3 > (3/4)/(3/4) = 1`.
- **Amended Statements (`PerturbationBounds.lean`)**:
  - `Papers.arxiv_2501_04229.isUnit_add_and_inv_eq_one_add_mul_inv` and `Papers.arxiv_2501_04229.exists_inv_add_eq_one_add_mul_inv` (for Lemma 2.2) and `Papers.arxiv_2501_04229.isUnit_add_and_inv_eq_inv_mul_one_add` and `Papers.arxiv_2501_04229.exists_inv_add_eq_inv_mul_one_add` (for Lemma 2.5) normalize `‖F‖ ≤ c ‖S‖` with a consistent constant `c` satisfying `c κ₂(S) < 1/2`, proving nonsingularity of `S + F` and the strict bound `‖J‖, ‖P‖ ≤ c κ₂(S) / (1 - c κ₂(S)) < 1`.

---

### Note 3: Spectral Radius `< 1` vs. Euclidean Operator Norm `< 1` in the Proof of Theorem 2.3

- **Location**: `docsiamart.tex`, Section 2.2, Theorem 2.3 (`lines 712–718`, proof of Theorem 2.3).
- **Note**: Lines 712–718 argue that because `ρ(T(α, ω)) < 1` by Theorem 2.1, one has `‖T(α, ω)(x - x̂^(k))‖ ≤ λ ‖x - x̂^(k)‖` with `λ < 1`. For non-normal iteration matrices `T(α, ω)`, `ρ(T(α, ω)) < 1` guarantees contraction in a similarity-weighted norm (`‖S T S⁻¹‖₂ < 1`), not in the unweighted Euclidean norm `‖·‖₂`: even when both `M` and `N` are strictly accretive, `‖T(α, ω)‖₂` can exceed `1`.
- **Lean Counterexample (`ForwardError.lean`)**:
  - `Papers.arxiv_2501_04229.exists_accretive_gadi_spectralRadius_lt_one_and_one_lt_norm`: on `Matrix (Fin 2) (Fin 2) ℝ`, `M = diag(2, 1/2)` and `N = [[1, 20], [0, 101]]` are both strictly accretive with `α = 1`, `ω = 0`, so `ρ(T(1, 0)) < 1`, yet `T(1, 0)_{0,1} = 1010/153` and hence `1 < ‖T(1, 0)‖₂`.
- **Amended Statements (`ForwardError.lean`)**:
  - `Papers.arxiv_2501_04229.norm_sub_gadiIR_le` states the one-step bound directly with `lam = ‖gadiIterMatrix M N α ω‖` (without requiring `lam < 1`), while `Papers.arxiv_2501_04229.norm_sub_gadiIR_le_of_bound` and `Papers.arxiv_2501_04229.gadiIR_forward_error_limsup` parameterize over any upper bound `‖gadiIterMatrix M N α ω‖ ≤ lam` (with `gadiAlphaF < 1` assumed explicitly when taking `k → ∞`).

---

### Note 4: Cross-Term Factor `8` vs. `4` in `β_F` (Theorem 2.3) and Asymptotic `limsup` Behavior in Corollary 2.4

- **Location**: `docsiamart.tex`, Section 2.2, Theorem 2.3 (`lines 589`, `726–727`, `734`, and `744`) and Corollary 2.4 (`lines 752–797`).
- **Note**:
  1. In the proof of Theorem 2.3, lines 726–727 contain the product `4(2 - ω) φ₂(n) κ̂(HS) u (1 + u_r) ((1 + u_f) ‖x - x̂^(k)‖ + 2 u_f ‖x‖)`. Distributing `4 × 2` yields coefficient `8(2 - ω) φ₂(n) κ̂(HS) u (1 + u_r) u_f` on `‖x‖`, whereas lines 589, 734, and 744 record `4` instead of `8`.
  2. Corollary 2.4 (`lines 758–796`) writes `lim_{k → ∞} x̂_k = x*` from the scalar inequality `‖x - x̂_{k+1}‖ ≤ α_F ‖x - x̂_k‖ + β_F ‖x‖` with `0 ≤ α_F < 1` and `0 ≤ β_F < 1`. Because rounding perturbations `G_k, F_k, Δr̂^(k), Δx̂^(k)` vary with `k`, a sequence satisfying this scalar inequality with `β_F > 0` can oscillate within the limiting ball without converging to a single vector `x*`.
  3. Line 760 writes the simplified limiting numerator as `ϕ_F(n) κ̂(HS) u` (omitting the `u_f` term later restored in line 794), which vanishes at `u = 0 < u_f` even when `β_F > 0`.
- **Lean Counterexamples (`ForwardError.lean`)**:
  - `Papers.arxiv_2501_04229.not_norm_sub_le_literal_four_betaF`: constructs a concrete `2 × 2` real GADI-IR step with strictly accretive `M = N = 10 I`, `‖T(1, 1)‖₂ = 101/121 < 1`, and `xk = x` satisfying every hypothesis of Theorem 2.3 for which `‖x - xk1‖ = 46682/14641` strictly exceeds the literal factor-`4` bound `1906/605`.
  - `Papers.arxiv_2501_04229.exists_recurrence_oscillating_not_convergent`: exhibits `x_hat k = x + (-1)^k • x` in `EuclideanSpace ℝ (Fin 2)` satisfying `‖x - x_hat (k + 1)‖ ≤ (1/2) ‖x - x_hat k‖ + (1/2) ‖x‖` for all `k` with `α_F = β_F = 1/2 < 1`, while `x_hat` has no limit.
  - `Papers.arxiv_2501_04229.exists_gadiBetaF_pos_simplified_zero`: shows `0 < gadiBetaF` at `u = 0`, `u_f = 1/10` while `(φ_F * hatK * u) / (1 - ψ_F * hatK * u_r) = 0` for all `φ_F, ψ_F`.
- **Amended Statements (`ForwardError.lean`)**:
  - `Papers.arxiv_2501_04229.gadiBetaF` uses the exact coefficient `8` on both `u_f` terms, proved in `Papers.arxiv_2501_04229.norm_sub_gadiIR_le` and `Papers.arxiv_2501_04229.norm_sub_gadiIR_le_of_bound`.
  - `Papers.arxiv_2501_04229.norm_sub_iterate_le_of_rec` and `Papers.arxiv_2501_04229.gadiIR_forward_error_limsup` prove the finite-step geometric bound, `Filter.limsup (fun k ↦ ‖x - x_hat k‖) atTop ≤ (β_F / (1 - α_F)) * ‖x‖`, and eventual bounds `< (β_F / (1 - α_F)) * ‖x‖ + ε` for every `ε > 0`.

---

### Note 5: Residual-Space Conjugate Operator `A T(α, ω) A⁻¹` in Theorem 2.6

- **Location**: `docsiamart.tex`, Section 2.3, Theorem 2.6 (`lines 874–878` and `line 890`, proof of Theorem 2.6).
- **Note**: Multiplying the iterate update on the left by `A` produces the unperturbed residual operator `I - p A S⁻¹ H⁻¹` (`p = (2 - ω)α`), which equals the similarity conjugate `A T(α, ω) A⁻¹` rather than `T(α, ω) = I - p S⁻¹ H⁻¹ A`. Lines 874–877 write `T(α, ω)(b - A x̂^(k))` and commute `A` across `S⁻¹`, `H⁻¹`, `P_k`, and `Q_k` (and line 890 drops a factor of `‖A‖` momentarily before restoring `κ̂(HS)` in line 900). While submultiplicativity preserves the perturbation norm bounds `p ‖A‖ ‖S⁻¹‖ ‖H⁻¹‖ ‖P_k‖`, `A` need not commute with `S⁻¹ H⁻¹` even for accretive splittings, so `‖A T(α, ω) A⁻¹‖₂` can strictly exceed `‖T(α, ω)‖₂`.
- **Lean Counterexample (`BackwardError.lean`)**:
  - `Papers.arxiv_2501_04229.exists_noncommuting_left_residual_op_ne_gadiIterMatrix`: for `M = diag(1, 2)` (strictly accretive), `N = [[0, 1], [-1, 0]]` (skew-symmetric, hence accretive), `A = M + N`, `α = 1`, and `ω = 1`, we have `I - A S⁻¹ H⁻¹ = A T(1, 1) A⁻¹ ≠ T(1, 1)` and `‖T(1, 1)‖₂ < ‖A T(1, 1) A⁻¹‖₂`.
- **Amended Statements (`BackwardError.lean`)**:
  - `Papers.arxiv_2501_04229.one_sub_smul_mul_inv_gadiS_mul_inv_gadiH_eq_conj` proves the exact identity `1 - ((2 - ω) * α) • (A * S⁻¹ * H⁻¹) = A * gadiIterMatrix M N α ω * A⁻¹`, and `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le_of_bound` and `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le` bound the relative residual using `lam ≥ ‖A * gadiIterMatrix M N α ω * A⁻¹‖`.

---

### Note 6: Positive-Semidefinite Hypothesis in (3.2)–(3.3) and Non-Antitonicity of `κ̂₂(HS)` in `α`

- **Location**: `docsiamart.tex`, Sections 3.1–3.2, `lines 980–985` (eq. (3.2)), `lines 995–1008` (eq. (3.3)), `line 1065` (eq. (3.5)), and `lines 1076–1092`.
- **Note**:
  1. Equation (3.2) states `κ₂(αI + U) = (α + σ_max(U)) / (α + σ_min(U))` (used in eq. (3.3) for `U = M, N`) without specifying that `U` is Hermitian positive semidefinite. For general accretive (e.g., skew-Hermitian) or symmetric indefinite matrices, the singular values of `αI + U` do not shift additively by `α`, and `αI + U` can even be singular for indefinite invertible `U`. (Line 1001 also omits a factor of `2` on `+ α²`, restored as `4α²` in line 1003, and line 1065 omits the factor `γ` present in line 1063 and Theorem 2.6.)
  2. Lines 1007–1008 state that `κ̂₂(HS)` in (3.3) is monotonically decreasing with respect to `α` (and lines 1076–1092 infer that `f(α, u_r, u_f)` is decreasing in `α`). Because `κ̂₂(HS) → 4` as `α → ∞` while `κ̂₂(HS)` can be `< 4` at moderate `α` (for example `κ̂₂ = 3/2` when `M = N = I` and `α = 1`), `κ̂₂(HS)` is not antitone in `α` even when `M` and `N` are Hermitian positive definite.
- **Lean Counterexamples (`RegularizationAnalysis.lean`)**:
  - `Papers.arxiv_2501_04229.not_eq_l2CondNumber_smul_one_add_skewHermitian_fin_three`: for skew-Hermitian accretive `U = [[0, -2, 0], [2, 0, 0], [0, 0, 0]]` on `Fin 3` and `α = 1`, `κ₂(I + U) = √5 ≠ 3 = (1 + σ_max(U)) / (1 + σ_min(U))`.
  - `Papers.arxiv_2501_04229.not_eq_l2CondNumber_smul_one_add_indefinite_fin_two`: for symmetric invertible `U = diag(1, -1)` on `Fin 2` and `α = 1`, `I + U` is singular (`¬ IsUnit (I + U)`, `σ_min(I + U) = 0`), whereas `(1 + σ_max(U)) / (1 + σ_min(U)) = 1`.
  - `Papers.arxiv_2501_04229.not_eq_l2CondNumber_smul_one_add_indefinite_nonsingular_fin_two`: for symmetric invertible `U = diag(1, -1/2)` on `Fin 2` and `α = 1`, `I + U = diag(2, 1/2)` is invertible with `κ₂(I + U) = 4 ≠ 4/3 = (1 + σ_max(U)) / (1 + σ_min(U))`.
  - `Papers.arxiv_2501_04229.not_antitone_gadiHatKappa_one` and `Papers.arxiv_2501_04229.not_antitone_gadiAlphaBPrecision_alpha_one`: for positive-definite `M = N = I` on `Fin 2`, `κ̂₂(αI + M, αI + N)` increases strictly from `3/2` at `α = 1` to `20/9` at `α = 2`, and `f(1, u_r, u_f) < f(2, u_r, u_f)`.
- **Amended Statements (`RegularizationAnalysis.lean`)**:
  - `Papers.arxiv_2501_04229.posSemidef_singularValues_smul_one_add`, `Papers.arxiv_2501_04229.posSemidef_l2CondNumber_smul_one_add`, `Papers.arxiv_2501_04229.posSemidef_l2CondNumber_smul_one_add_antitone`, and `Papers.arxiv_2501_04229.posSemidef_gadiHatKappa_eq` establish equations (3.2)–(3.3) and antitonicity of `κ₂(αI + U)` under `U.PosSemidef` (`M.PosSemidef`, `N.PosSemidef`) and `0 < α`.
  - `Papers.arxiv_2501_04229.tendsto_gadiHatKappa_atTop` proves `lim_{α → ∞} κ̂₂(αI + M, αI + N) = 4` unconditionally for all square matrices `M, N`, and `Papers.arxiv_2501_04229.gadiAlphaBPrecision_mono` proves monotonicity of `α_B` in `(u_r, u_f)` for fixed `α`.

## Source & Attribution

- **Title**: *Three-precision iterative refinement with parameter regularization and prediction for solving large sparse linear systems*
- **Author(s)**: Jifeng Ge, Juan Zhang
- **Copyright**: Copyright © 2025 Jifeng Ge, Juan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04229 (`arXiv:2501.04229v5`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the mathematical definitions, GADI convergence theory, mixed-precision iterative refinement (`GADI-IR`) forward and backward rounding-error analyses, regularization condition-number identities and asymptotics, and benchmark discretizations and matrix equations from `arXiv:2501.04229v5` (`docsiamart.tex`).

All matrices, vectors, operator norms, singular values, condition numbers, accretive splittings, and Kronecker sums are modeled on canonical types (`Matrix ι ι 𝕜`, `EuclideanSpace 𝕜 ι`, `LinearMap.singularValues`, `Matrix.l2CondNumber`, `Matrix.IsAccretive`, `Matrix.IsStrictlyAccretive`, `Matrix.accretiveCayley`, `Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.kroneckerSum`, and `Matrix.kroneckerSum3`) over `ℝ` and `ℂ` (`[RCLike 𝕜]`).

**Scope boundary**: Every mathematical definition, lemma, theorem, corollary, displayed equation derivation, and benchmark linear/matrix equation model in Sections 1.4, 2.1–2.3, 3.1–3.2, and 4.1–4.3 of `docsiamart.tex` is formalized under standard Lean axioms. Empirical numerical tables and figures and the empirical FP32 Gaussian Process Regression (GPR) training-set workflow description in Section 3.3 (`lines 1105–1163`) contain no formal mathematical theorem statements and are outside theorem scope. Several compiled statements in `docsiamart.tex` require explicit standing hypotheses or minor algebraic/analytic repairs; all six statement discrepancies, together with compiling Lean counterexamples and amended theorems, are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`docsiamart.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| §1.4 & §2.1 (`lines 399–445`, Eq. (2.3), Theorem 2.1) | `Papers/arxiv_2501_04229/GadiConvergence.lean` | `Papers.arxiv_2501_04229.gadiH`, `Papers.arxiv_2501_04229.gadiS`, `Papers.arxiv_2501_04229.gadiIterMatrix`, `Papers.arxiv_2501_04229.gadiHalfStep`, `Papers.arxiv_2501_04229.gadiStep`, `Papers.arxiv_2501_04229.gadiStep_iterate_sub`, `Papers.arxiv_2501_04229.gadiIterMatrix_conj_accretiveCayley`, `Papers.arxiv_2501_04229.tendsto_gadiStep_iterate_of_mulVec_eq`, `Papers.arxiv_2501_04229.spectralRadius_gadiIterMatrix_lt_one`, `Papers.arxiv_2501_04229.spectralRadius_map_gadiIterMatrix_lt_one` |
| §2.2–§2.3 (`lines 516–596`, `807–845`, Lemma 2.2, Lemma 2.5) | `Papers/arxiv_2501_04229/PerturbationBounds.lean` | `Papers.arxiv_2501_04229.gadiPerturbBound`, `Papers.arxiv_2501_04229.gadiHatKappa`, `Papers.arxiv_2501_04229.mul_l2_opNorm_inv_mul_inv_mul_le_gadiHatKappa_of_splitting`, `Papers.arxiv_2501_04229.leftPerturbFactor`, `Papers.arxiv_2501_04229.rightPerturbFactor`, `Papers.arxiv_2501_04229.isUnit_add_and_inv_eq_one_add_mul_inv`, `Papers.arxiv_2501_04229.isUnit_add_and_inv_eq_inv_mul_one_add` |
| §2.1–§2.2 (`lines 473–486`, `511–804`, GADI-IR Algorithm, Theorem 2.3, Corollary 2.4) | `Papers/arxiv_2501_04229/ForwardError.lean` | `Papers.arxiv_2501_04229.gadiAlphaF`, `Papers.arxiv_2501_04229.gadiBetaF`, `Papers.arxiv_2501_04229.gadiTheta`, `Papers.arxiv_2501_04229.norm_sub_gadiIR_le`, `Papers.arxiv_2501_04229.norm_sub_gadiIR_le_of_bound`, `Papers.arxiv_2501_04229.norm_sub_iterate_le_of_rec`, `Papers.arxiv_2501_04229.gadiIR_forward_error_limsup` |
| §2.3 (`lines 807–959`, Theorem 2.6) | `Papers/arxiv_2501_04229/BackwardError.lean` | `Papers.arxiv_2501_04229.gadiAlphaB`, `Papers.arxiv_2501_04229.gadiBetaB`, `Papers.arxiv_2501_04229.gadiEta`, `Papers.arxiv_2501_04229.one_sub_smul_mul_inv_gadiS_mul_inv_gadiH_eq_conj`, `Papers.arxiv_2501_04229.l2_opNorm_yk_le_of_dxk_bound`, `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le_of_bound`, `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le` |
| §3.1–§3.2 (`lines 961–1103`, eqs. (3.1)–(3.6)) | `Papers/arxiv_2501_04229/RegularizationAnalysis.lean` | `Papers.arxiv_2501_04229.posSemidef_singularValues_smul_one_add`, `Papers.arxiv_2501_04229.posSemidef_l2CondNumber_smul_one_add`, `Papers.arxiv_2501_04229.posSemidef_l2CondNumber_smul_one_add_antitone`, `Papers.arxiv_2501_04229.posSemidef_gadiHatKappa_eq`, `Papers.arxiv_2501_04229.tendsto_gadiHatKappa_atTop`, `Papers.arxiv_2501_04229.gadiAlphaBPrecision`, `Papers.arxiv_2501_04229.gadiAlphaBPrecision_mono`, `Papers.arxiv_2501_04229.div_norm_residual_gadiIR_le_precision` |
| §4.1–§4.3 (`lines 1168–1615`, Numerical Experiments) | `Papers/arxiv_2501_04229/ModelApplications.lean` | `Papers.arxiv_2501_04229.convDiffMatrix3D`, `Papers.arxiv_2501_04229.convDiffHssH_eq_kroneckerSum3_poissonTridiag`, `Papers.arxiv_2501_04229.convDiff3D_gadi_converges`, `Papers.arxiv_2501_04229.careResidual_add_eq`, `Papers.arxiv_2501_04229.care_newton_inner_gadi_converges`, `Papers.arxiv_2501_04229.gadiAB_sylvester_converges`, `Papers.arxiv_2501_04229.gadiAB_sylvester_spectralRadius_lt_one`, `Papers.arxiv_2501_04229.sylvesterBenchmark_gadiAB_converges`, `Papers.arxiv_2501_04229.exists_joint_gadiIR_witness_fin_two` |

## Mathematical Highlights

1. **Accretive Cayley Similarity and Global GADI Convergence (`GadiConvergence.lean`)**:
   Establishes the exact polynomial splitting identity `(αI + M)(αI + N) - (2 - ω)α(M + N) = α²I + MN - (1 - ω)α(M + N)` and proves that conjugating `T(α, ω)` by `S = αI + N` yields the convex combination `(ω / 2) I + (1 - ω / 2) C(α⁻¹M) C(α⁻¹N)` of accretive Cayley transforms. Whenever `M` and `N` are accretive with at least one strictly accretive, `α > 0`, and `ω ∈ [0, 2)`, the `S`-conjugate has Euclidean operator norm `< 1`, `ρ(T(α, ω)) < 1`, and the GADI iterates converge globally to `A⁻¹ b`.
2. **Mixed-Precision Forward and Backward Rounding Error Bounds (`PerturbationBounds.lean`, `ForwardError.lean`, `BackwardError.lean`)**:
   Formalizes left and right Neumann-type inverse perturbation factors `(S + F)⁻¹ = (I + J)S⁻¹ = S⁻¹(I + P)` with `‖J‖, ‖P‖ ≤ c κ₂(S) / (1 - c κ₂(S)) < 1` under `c κ₂(S) < 1/2`, proves the regularized condition inequality `α ‖H⁻¹‖₂ ‖S⁻¹‖₂ ‖A‖₂ ≤ κ̂₂(HS)`, derives the one-step and `Filter.limsup` forward-error bounds for three-precision `(u_r, u_f, u)` GADI-IR, and proves the relative residual backward-error contraction inequality using the exact residual-space operator `I - p A S⁻¹ H⁻¹ = A T(α, ω) A⁻¹`.
3. **Shifted Positive-Semidefinite Conditioning and Asymptotics (`RegularizationAnalysis.lean`)**:
   Proves that for Hermitian positive-semidefinite `U` and `α > 0`, `σ_k(αI + U) = α + σ_k(U)` and `κ₂(αI + U) = (α + σ_max(U)) / (α + σ_min(U))` is monotonically nonincreasing in `α`, derives the closed-form expression for `κ̂₂(HS)` when `M` and `N` are positive semidefinite, proves unconditionally for arbitrary square matrices `M, N` on a nonempty finite index set that `lim_{α → ∞} κ̂₂(αI + M, αI + N) = 4`, and proves monotonicity of `α_B` in `(u_r, u_f)`.
4. **Benchmark PDE / Control / Matrix Equations and Joint Non-Vacuity (`ModelApplications.lean`)**:
   Verifies that the symmetric part of the 3D centered finite-difference convection-diffusion matrix equals the 3-factor Kronecker sum of the 1D Poisson tridiagonal matrix and hence GADI-HSS converges unconditionally for all grid sizes `n`, `α > 0`, and `ω ∈ [0, 2)`; formalizes the exact quadratic expansion of the continuous-time algebraic Riccati residual and unique solvability + inner GADI convergence for the Newton-Lyapunov step over `[RCLike 𝕜]`; proves global convergence of GADI-AB for continuous Sylvester equations with accretive coefficients over `[RCLike 𝕜]` together with its specialization to the Section 4.3 tridiagonal benchmark; and constructs `Papers.arxiv_2501_04229.exists_joint_gadiIR_witness_fin_two` verifying all GADI-IR hypotheses simultaneously with IEEE FP16/FP64 unit roundoffs (`u_r = 2⁻¹¹`, `u = u_f = 2⁻⁵³`).
