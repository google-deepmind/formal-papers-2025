# Gaussian Behaviors: Representations and Data-Driven Control

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **András Sasfi, Ivan Markovsky, Alberto Padoan, and Florian Dörfler**, *"Gaussian behaviors: representations and data-driven control"* (`arXiv:2504.15838v2`, Proc. IEEE 64th Conference on Decision and Control, 2025, pp. 1993–1998).

## Formalization Notes

The notes below record four typographical discrepancies in `main.tex` (`arXiv:2504.15838v2`) identified during formalization, together with their corrected statements and compiling counterexamples in `Papers/arxiv_2504_15838/Counterexamples.lean`.

1. **Missing square in the weighted quadratic form notation (`main.tex:137`, Section II.A)**
   - **Preprint statement**: Defines the weighted (semi-)norm of `x` by `‖x‖_M = xᵀ M x` for `M ∈ 𝕊_{> 0}` (`𝕊_{≥ 0}`), omitting the square on the left-hand side, whereas the rest of the paper (e.g., Section IV.A, Section IV.B, the proof of Theorem 1, and Eq. `(15)` in Section IV.C) writes `‖x‖_M² = xᵀ M x`.
   - **Note**: As written without the square, `x ↦ xᵀ M x` is quadratic (`x ↦ ‖2x‖_M = 4 ‖x‖_M`) rather than positively homogeneous of degree `1`.
   - **Formalization & Counterexample**: `Papers.arxiv_2504_15838.weightedNormSq` formalizes `xᵀ M x`; `erratum_weighted_norm_not_homogeneous` verifies `weightedNormSq 1 (2 • e₀) = 4 ≠ 2 * weightedNormSq 1 e₀`.

2. **Transposed pseudoinverse projector order in estimated predictive covariance (`main.tex:397`, Lemma 2, Eq. `(9)`)**
   - **Preprint statement**: Prints `Σ̂_pred = (1 / D) W_dep (I - W_free (W_free)†) (W_dep)ᵀ`.
   - **Note**: Since `W_free` has dimensions `d_free × D` and `W_dep` has dimensions `d_dep × D`, `W_free (W_free)†` has dimensions `d_free × d_free` rather than `D × D` (row-space projection instead of column/sample-space orthogonal projection onto `ker(W_free)`). Even when `d_free = D`, `I - W_free W_free†` differs from `I_D - W_free† W_free`.
   - **Formalization & Counterexample**: `Papers.arxiv_2504_15838.lemma_pred_estim_cov` uses `1 - W_free.pinv * W_free`; `erratum_pred_estim_cov_projector_order` exhibits `2 × 2` `W_free` and `1 × 2` `W_dep` (`D = 2`) where the true conditional covariance is `0` while `(1 / 2) W_dep (I - W_free W_free†) W_depᵀ = (1 / 4) I₁ ≠ 0`.

3. **Output tracking weight matrix in expected cost decomposition (`main.tex:444`, Section IV.A)**
   - **Preprint statement**: Prints `𝔼_{𝒩(μ̂_pred, Σ̂_pred)}[J̃(u_f)] = ‖u_f - u_ref‖_R² + ‖μ̂_pred - y_ref‖_R² + tr(Q Σ̂_pred)`, using `R` instead of `Q` on `μ̂_pred - y_ref`.
   - **Note**: Because `μ̂_pred, y_ref ∈ ℝ^{d_y}` whereas `R` weights `u_f ∈ ℝ^{d_u}`, the output tracking term carries weight `Q`.
   - **Formalization & Counterexample**: `Papers.arxiv_2504_15838.expectedControlCost_eq` uses `weightedNormSq Q (μ_y - y_ref)`; `erratum_expected_cost_output_weight` shows on `R = I₁`, `Q = 2 I₁`, `u_f = u_ref = 0`, `μ_y = [1]`, `y_ref = 0`, `S_y = I₁` that `expectedControlCost = 4` whereas using `R` gives `3`.

4. **Omitted `1 / 2` factor from KL divergence in distributionally robust dual (`main.tex:578`, `593–594`, `606–607`, Theorem 2)**
   - **Preprint statement**: Writes `μ⋆ = (λ Σ̂_pred⁻¹ - Q)⁻¹ (λ Σ̂_pred⁻¹ μ̂_pred - Q y_ref)` in Theorem 2 (`main.tex:578`), and correspondingly `λ Σ̂_pred⁻¹` and `λ²` in `(15)` (`main.tex:593–594`) and `H(λ)` (`main.tex:606–607`).
   - **Note**: Because `D_KL(𝒩(μ, Σ_pred) ‖ 𝒩(μ̂_pred, Σ̂_pred)) = (1 / 2) ‖μ - μ̂_pred‖_{Σ̂_pred⁻¹}² + c`, differentiating `ℒ(μ, λ) = 𝔼[J̃(u_f)] - λ (D_KL - ε)` with respect to `μ` yields `2 Q (μ - y_ref) - λ Σ̂_pred⁻¹ (μ - μ̂_pred) = 0`, so every occurrence of `λ Σ̂_pred⁻¹` in `μ⋆`, `(15)`, and `H(λ)` carries a factor of `1 / 2` (and `λ² / 4` in the quadratic term of `H(λ)`).
   - **Formalization & Counterexample**: `Papers.arxiv_2504_15838.drcWorstCaseMean`, `drc_final_opt_eq_final_cvx`, and `drcRobustHessian` use `(λ / 2) • S_hat_pred⁻¹` and `λ ^ 2 / 4`; `erratum_drc_worst_case_mean_missing_half` verifies on scalar `R = Q = S_pred = Ŝ_pred = 1`, `u_f = u_ref = y_ref = 0`, `μ̂_pred = [1]`, `λ = 4`, `ε = 0` that `μ⋆ = [2]` achieves the global maximum `ℒ = 3`, whereas `(λ Ŝ_pred⁻¹ - Q)⁻¹ (λ Ŝ_pred⁻¹ μ̂_pred - Q y_ref) = [4 / 3]` achieves only `23 / 9 < 3`.

## Source & Attribution

- **Title**: *Gaussian behaviors: representations and data-driven control*
- **Author(s)**: András Sasfi, Ivan Markovsky, Alberto Padoan, Florian Dörfler
- **Copyright**: Copyright © 2025 András Sasfi, Ivan Markovsky, Alberto Padoan, Florian Dörfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15838 (`arXiv:2504.15838v2`); DOI: https://doi.org/10.1109/CDC57313.2025.11312426; Proc. IEEE 64th Conference on Decision and Control, Rio de Janeiro, Brazil, 2025, pp. 1993-1998
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `arXiv:2504.15838v2` (`main.tex`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Informal remarks describing empirical numerical experiments (`main.tex:612–613`) and optional semidefinite programming duality under Slater's condition (`main.tex:424–431`, `616–621`) are non-theorem prose commentary. Four minor typographical discrepancies in the preprint are documented with compiling counterexamples and corrected statements in `## Formalization Notes`.

## Module Overview

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2504_15838.Defs` | Sec. II.A (`main.tex:133–138`), Sec. II.D (`195–201`), Def. 1 (`244–255`), Sec. III.A (`264–286`), Sec. IV (`415–420`, `444`) | `weightedNormSq`, `GaussianBehavior`, `GaussianBehavior.IsLinear`, `predictiveMean`, `predictiveCov`, `GaussianBehavior.predictive`, `controlCost`, `expectedControlCost`, `expectedControlCost_eq` |
| `Papers.arxiv_2504_15838.SystemRepresentations` | Sec. II.C (`main.tex:160–187`), Sec. III.A (`286`), Sec. III.B (`305–350`), Prop. 1 (`317–336`) | `multivariateGaussian_map_affine`, `conditional_gaussian_joint_law`, `deterministic_behavior_law`, `singular_linear_behavior_support`, `stochastic_ss_output_eq`, `prop_ss_stochastic_equivalence`, `lyapunov_steady_state_cov` |
| `Papers.arxiv_2504_15838.Identification` | Sec. III.C (`main.tex:363`, `389`), Lemma 1 (`369–379`), Lemma 2 (`392–403`) | `empCov`, `empCov_posDef_of_vecMul_injective`, `gaussianLikelihood`, `log_det_le_trace_sub_card`, `lemma_mle_gaussian_cov`, `subspacePredictor_eq`, `lemma_pred_estim_mean`, `lemma_pred_estim_cov`, `lemma_pred_estim`, `hatSigmaPred_posDef_of_vecMul_injective` |
| `Papers.arxiv_2504_15838.Control` | Sec. IV.A (`main.tex:439–446`), Sec. IV.B (`455–553`), Thm. 1 (`483–553`), Sec. IV.C (`561–611`), Thm. 2 (`570–585`) | `spcObjective`, `ceObjective`, `isMinOn_ceObjective_iff_isMinOn_spcObjective`, `deepcProjectedReg_decomp`, `deepcProjectedReg_part_eq_klDiv`, `thm_deepc_eqv`, `drcInnerLagrangian`, `drcWorstCaseMean`, `thm_final`, `drc_final_opt_eq_final_cvx`, `drcRobustHessian`, `drc_final_cvx_quadratic_hessian`, `convexOn_drc_final_cvx` |
| `Papers.arxiv_2504_15838.Counterexamples` | Sec. II.A (`137`), Def. 1 (`244`), Lemma 2 (`397`), Sec. IV.A (`444`), Thm. 2 (`578`) | `nonvacuous_linear_gaussian_behavior`, `nonvacuous_drc_joint_hypotheses`, `erratum_weighted_norm_not_homogeneous`, `erratum_pred_estim_cov_projector_order`, `erratum_expected_cost_output_weight`, `erratum_drc_worst_case_mean_missing_half` |
