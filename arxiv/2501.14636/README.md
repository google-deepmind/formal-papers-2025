# A Paired Autoencoder Framework for Inverse Problems via Bayes Risk Minimization (`arXiv:2501.14636v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Emma Hart, Julianne Chung, and Matthias Chung**, *"A Paired Autoencoder Framework for Inverse Problems via Bayes Risk Minimization"* (`arXiv:2501.14636v1`, 2025).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Emma Hart, Julianne Chung, and Matthias Chung, *"A Paired Autoencoder Framework for Inverse Problems via Bayes Risk Minimization"* (`arXiv:2501.14636v1`), together with compiling Lean counterexamples and amended theorems in `namespace Papers.arxiv_2501_14636`.

---

### 1. Uncompressed Rank-Deficient Empirical PAIR Surrogate Formulas (Section 3.2.2)

- **Source Location**: `article.tex:459-475`, Section 3.2.2 (*Empirical Bayes risk minimization*), uncompressed noiseless connections (`B = A X`, `r_X = n`, `r_B = q`) when `\mathrm{rank}(X) = k < n` (`arXiv:2501.14636v1`).
- **Note**:
  1. **Matrix dimensions of the block-padded projector**: In the displayed equations for `\widehat{P}` and `\widehat{P}^\dagger` when `\mathrm{rank}(X) = k < n` (`article.tex:462-475`),
     $$\widehat{P} = A \begin{bmatrix} U_{X,k} U_{X,k}^\top & 0 \\ 0 & 0 \end{bmatrix}, \qquad \widehat{P}^\dagger = A^{-1} B B^\dagger = A^{-1} \begin{bmatrix} U_{B,k} U_{B,k}^\top & 0 \\ 0 & 0 \end{bmatrix},$$
     the truncated singular matrix `U_{X,k}` has dimensions `n × k`, so `U_{X,k} U_{X,k}^\top = U_X \begin{bmatrix} I_k & 0 \\ 0 & 0 \end{bmatrix} U_X^\top` is already an `n × n` matrix. Padding `U_{X,k} U_{X,k}^\top` with a `(n - k) × (n - k)` zero block yields a `(2n - k) × (2n - k)` matrix rather than an `n × n` matrix (and similarly `(2q - k) × (2q - k)` for `U_{B,k} U_{B,k}^\top`).
  2. **Coordinate-block projection mismatch**: If the right-hand block matrix is instead read as the `n × n` top-left coordinate-block projector `\begin{bmatrix} I_k & 0 \\ 0 & 0 \end{bmatrix}` (omitting the outer orthogonal factors `U_X` and `U_X^\top`), it disagrees with `B X^\dagger = A U_{X,k} U_{X,k}^\top` whenever the column space of `X` is not spanned by the first `k` standard basis vectors (and analogously `A^{-1} \begin{bmatrix} I_k & 0 \\ 0 & 0 \end{bmatrix} \neq A^{-1} U_{B,k} U_{B,k}^\top`).
  3. **Dependence on latent change-of-basis matrices `K_X` and `K_B` when `r_X = n > k`**: When `k = \mathrm{rank}(X) < n = r_X`, the empirical latent matrix `Z_X = K_X^{-1} U_X^\top X` is rank-deficient, and the Moore–Penrose pseudoinverse satisfies `(K_X^{-1} M)^\dagger = M^\dagger K_X` when `K_X` is orthogonal (`K_X^\top K_X = I_n`, in particular `K_X = I_n` as used in Section 4.1), whereas a general invertible matrix `K_X` gives `\widehat{P} \neq B X^\dagger` (and analogously `\widehat{P}^\dagger \neq X B^\dagger` for non-orthogonal `K_B` when `r_B = q > k`).
- **Lean Counterexamples & Amended Statements** ([EmpiricalPAIR.lean](Papers/arxiv_2501_14636/EmpiricalPAIR.lean)):
  - `erratum_rankDeficient_block_dim_mismatch`: exhibits `n = 2`, `k = 1` where `Matrix.fromBlocks (U_k * U_kᵀ) 0 0 0` has dimension `3 × 3` while `B * X.pinv` has dimension `2 × 2`.
  - `erratum_rankDeficient_coordTrunc_counterexample`: exhibits `X = Matrix.of ![![1, 0], ![1, 0]]`, `A = 1`, `B = A * X` on `Fin 2` (`\mathrm{rank}(X) = 1`) where `B * X.pinv = U_{X,1} * U_{X,1}ᵀ = (1/2) • ![![1, 1], ![1, 1]]` differs from the coordinate projector `Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 = ![![1, 0], ![0, 0]]` in both the forward and inverse cases.
  - `erratum_rankDeficient_nonOrthogonal_KX_counterexample` and `erratum_rankDeficient_nonOrthogonal_KB_counterexample`: exhibit `X = B = Matrix.of ![![1, 0], ![0, 0]]` with invertible non-orthogonal `K_X = Matrix.of ![![1, 1], ![0, 1]]` (resp. `K_B`) where `\widehat{P} = ![![1, -1], ![0, 0]] \neq ![![1, 0], ![0, 0]] = B * X.pinv`.
  - **Amended Theorems**: `empirical_uncompressed_forward_rankDeficient_repaired` proves `B * X.pinv = A * (U_{X,k} * U_{X,k}ᵀ)`, `(B * X.pinv) * X = B`, and `(B * X.pinv).toEuclideanLin x = A.toEuclideanLin x` for every `x` in the column space of `U_{X,k}`; `empiricalOptimalPAIR_uncompressed_forward_rankDeficient` proves `\widehat{P} = B * X.pinv = A * (U_{X,k} * U_{X,k}ᵀ)` under orthogonal `K_X`; and `empirical_uncompressed_inverse_rankDeficient_repaired` / `empiricalOptimalPAIR_uncompressed_inverse_rankDeficient` prove the symmetric inverse identities.

---

### 2. Prediction Autoencoder Relative Difference Formula and Figure Axis Labels (Section 4.2.2)

- **Source Location**: `article.tex:604-623`, Section 4.2.2 (*Evaluation metrics from PAIR*), second bulleted display equation, together with Figure 8 (`article.tex:638-659`) and Figure 9 (`article.tex:661-672`) (`arXiv:2501.14636v1`).
- **Note**:
  1. In Section 4.2.2 (`article.tex:606-609`), the prose defines the second metric as *"the relative difference between the original and autoencoded prediction"*, matching Figure 8 (`\|(d_x \circ e_x)(x_{\mathrm{pred}}) - x_{\mathrm{pred}}\|_2 / \|x_{\mathrm{pred}}\|_2`, `article.tex:650`), whereas the bulleted display formula omits `- x_{\mathrm{pred}}` in the numerator and writes
     $$\frac{\|(d_x \circ e_x)(x_{\mathrm{pred}})\|_2}{\|x_{\mathrm{pred}}\|_2}.$$
     On any nonzero linear PAIR prediction `x_{\mathrm{pred}} = D_X M^\dagger E_B b` satisfying `E_X D_X = I`, `(d_x \circ e_x)(x_{\mathrm{pred}}) = x_{\mathrm{pred}}`, so the true relative difference is `0`, whereas the expression without `- x_{\mathrm{pred}}` evaluates to `1`.
  2. Conversely, in Figure 8 (`article.tex:646`), the first subcaption writes `\|(d_b \circ e_b)(b)\|_2 / \|b\|_2` (omitting `- b` present in the text display `\|(d_b \circ e_b)(b) - b\|_2 / \|b\|_2` at `article.tex:604`), and in Figure 9 (`article.tex:666-667`), the horizontal axis label duplicates the vertical axis label `\|M^\dagger e_b(b) - e_x(x_{\mathrm{pred}})\|_2 / \|e_x(x_{\mathrm{pred}})\|_2` instead of the latent parameter-space metric `\|M e_x(x_{\mathrm{pred}}) - e_b(b)\|_2 / \|e_b(b)\|_2`.
- **Lean Counterexample & Amended Identity** ([EvaluationMetrics.lean](Papers/arxiv_2501_14636/EvaluationMetrics.lean)):
  - `erratum_predAutoencoderRelDiff_counterexample`: constructs `E_X = Matrix.of ![![1, 0]]`, `D_X = E_Xᵀ`, and `xPred = WithLp.toLp 2 ![2, 0]` in `EuclideanSpace ℝ (Fin 2)` and proves `predAutoencoderRelDiff E_X.toEuclideanLin D_X.toEuclideanLin xPred = 0` while `predAutoencoderOmittedRelDiff E_X.toEuclideanLin D_X.toEuclideanLin xPred = 1`.
  - `predAutoencoderRelDiff_pairInverse_eq_zero`: proves `predAutoencoderRelDiff eX dX (pairInverse dX mDag eB b) = 0` whenever `∀ z, eX (dX z) = z`.

---

### 3. Implicit Dimension Conditions in Proposition 3.4 and Minor Notational Typos (Sections 3.2.1–3.2.2)

- **Source Location**: `article.tex:307`, Theorem 3.3 (`article.tex:367-378`), and Section 3.2.2 / Proposition 3.4 (`article.tex:419-457`, Eq. (3.18)) (`arXiv:2501.14636v1`).
- **Note**:
  1. **Paired sample count `Q = N`**: Section 3.2.2 (`article.tex:419-420`) initially introduces `X ∈ ℝ^{n × N}` and `B ∈ ℝ^{q × Q}`, while the latent least-squares objectives `\|M Z_X - Z_B\|_F` and `\|M^\dagger Z_B - Z_X\|_F` (`article.tex:426`) and the paired latent matrices in Section 4 (`article.tex:603`) require paired sample count `Q = N`.
  2. **SVD truncation bounds `r_X ≤ min(n, N)` and `r_B ≤ min(q, N)`**: Proposition 3.4 (`article.tex:434-441`, Eq. (3.18)) and its proof (`article.tex:443-456`) form the truncated SVD factors `Σ_{X, r_X}, V_{X, r_X}` and `Σ_{B, r_B}, V_{B, r_B}`, which require `r_X ≤ min(n, N)` (implicit in `σ_{r_X}(X) > 0`) and `r_B ≤ min(q, N)`. In `EmpiricalPAIR.lean`, `empiricalOptimalPAIR_forwardMatrix` and `empiricalOptimalPAIR_inverseMatrix` make `Q = N`, `hrX_min : rX ≤ min n N`, and `hrB_min : rB ≤ min q N` explicit.
  3. **Minor notational typos**: `article.tex:307` writes `D_b ∈ ℝ^{q × r_q}` and `article.tex:422` writes `D_b ∈ ℝ^{n × r_b}` for `D_b ∈ ℝ^{q × r_b}`; Theorem 3.3 (`article.tex:376`) writes `U_{L_{r_x}}^\top` for `U_{L_x, r_x}^\top` (corrected in the proof at `article.tex:404`); and `article.tex:457` writes `\widehat{P}` for the inverse surrogate `\widehat{P}^\dagger`.

## Source & Attribution

- **Title**: *A Paired Autoencoder Framework for Inverse Problems via Bayes Risk Minimization*
- **Author(s)**: Emma Hart, Julianne Chung, Matthias Chung
- **Copyright**: Copyright © 2025 Emma Hart, Julianne Chung, Matthias Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14636 (`arXiv:2501.14636v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Formalized Version**: `arXiv:2501.14636v1` (exact source preprint in the source archive).
- **Axioms & Completeness**: All mathematical theorems, propositions, surrogate identities, and evaluation metrics in Sections 2, 3, and 4 are proved completely (`0` `sorry`s) in Lean 4 (`v4.36.0`) using only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` (no external axioms or open conjectures).
- **Experimental Sections**: Empirical numerical experiments (the CT Shepp–Logan phantom simulations in Section 4.1 and the MNIST/notMNIST convolutional autoencoder training runs in Section 4.2) are computational benchmarks rather than formal theorem statements; their training objectives, truncated SVD baselines, and all five PAIR evaluation metrics are formally defined and analyzed in `EvaluationMetrics.lean`.
- **Formalization notes**: Mathematical discrepancies and implicit dimensional conventions in `arXiv:2501.14636v1` (the rank-deficient uncompressed block-matrix formulas in Section 3.2.2, the omitted `- x_pred` subtraction in the Section 4.2.2 prediction autoencoder relative difference formula and figure labels, and the implicit paired-sample/truncation bounds in Proposition 3.4) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure & Source Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2501_14636` across the six modules under [Papers/arxiv_2501_14636/](Papers/arxiv_2501_14636/).

| Module | Paper Section | Key Definitions & Theorems |
| --- | --- | --- |
| [ProbabilisticMoments.lean](Papers/arxiv_2501_14636/ProbabilisticMoments.lean) | Sections 2 & 3 | `edNetwork`, `empiricalEDLoss`, `pairForward`, `pairInverse`, Frobenius quadratic completion (`frobenius_norm_mul_sub_sq_add_completion`), linear observation second moments (`secondMomentMatrix_linearObs`, `posDef_secondMomentMatrix_linearObs`, `integral_norm_latentInverse_sub_sq`) |
| [TruncatedSVD.lean](Papers/arxiv_2501_14636/TruncatedSVD.lean) | Sections 3.1–3.2 | `leftSingularCols`, `rightSingularCols`, `sigmaTruncMatrix`, `truncatedSVDMatrix`, Eckart–Young–Mirsky optimality & gap uniqueness, `pinv_truncatedSVDMatrix`, `pinv_eq_full_svd`, `isUnit_mul_posDef_mul_transpose` |
| [LinearAutoencoder.lean](Papers/arxiv_2501_14636/LinearAutoencoder.lean) | Section 3.1 (Theorem 3.1) | `LinearAutoencoder`, `gaugeTransform`, `bayesLinearAutoencoderRisk_eq_frobenius`, full-rank Bayes optimality, minimal Frobenius norm, and uniqueness iff (`bayesLinearAutoencoder_fullRank_opt`, `bayesLinearAutoencoder_prob_opt`), `sampleSecondMomentMatrix`, rank-deficient empirical Bayes optimality (`empiricalLinearAutoencoder_full_opt`) |
| [BayesPAIR.lean](Papers/arxiv_2501_14636/BayesPAIR.lean) | Section 3.2.1 (Theorems 3.2–3.3) | `LinearPAIR`, `bayesLatentForwardMap_opt`, `bayesLatentInverseMap_opt`, `bayesOptimalPAIR`, closed-form forward/inverse surrogates (`bayesOptimalPAIR_forwardMatrix`, `bayesOptimalPAIR_inverseMatrix`), uncompressed recovery (`bayesOptimalPAIR_forwardMatrix_uncompressed`, `bayesOptimalPAIR_inverseMatrix_uncompressed`, `bayesOptimalPAIR_inverseMatrix_uncompressed_noiseless`) |
| [EmpiricalPAIR.lean](Papers/arxiv_2501_14636/EmpiricalPAIR.lean) | Section 3.2.2 (Proposition 3.4) | `empiricalLatentForwardMap_opt`, `empiricalLatentInverseMap_opt`, `EmpiricalPAIR`, `empiricalOptimalPAIR`, closed-form empirical surrogates (`empiricalOptimalPAIR_forwardMatrix`, `empiricalOptimalPAIR_inverseMatrix`), full-rank and repaired rank-deficient uncompressed formulas, and `Fin 2` counterexample witnesses |
| [EvaluationMetrics.lean](Papers/arxiv_2501_14636/EvaluationMetrics.lean) | Section 4 | `tsvdForwardMatrix`, `tsvdInverseMatrix`, `relativeError`, `norm_leftSingularCols_proj_sub_self_sq_anti`, `nonlinearAutoencoderMSE`, `latentRepMatrix`, all five PAIR evaluation metrics (`obsAutoencoderRelDiff`, `predAutoencoderRelDiff`, `relResidualEstimate`, `latentDataRelDiff`, `latentParamRelDiff`), vanishing theorems on PAIR predictions, and `jointLinearPAIR_intendedDomain_witness` |
