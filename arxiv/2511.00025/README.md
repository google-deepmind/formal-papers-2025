# On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.00025` (*On the Structure of Floating-Point Noise in
Batch-Invariant GPU Matrix Multiplication* by Tadisetty Sai Yashwanth).

## Formalization Notes

The notes below record a numerical discrepancy identified while formalizing **Tadisetty Sai
Yashwanth**, *"On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix
Multiplication"* (`arXiv:2511.00025`, submitted 2025-10-26, `neurips_2025.tex`).

---

### 1. Coordinate-1 Deviation in the Appendix C Three-Logit Flip Example

- **Source location (`arXiv:2511.00025`)**:
  - Appendix C ("Intuitive Example: What a Prediction Flip Means"), `neurips_2025.tex`, lines 420–433.
- **Note**:
  Appendix C considers the three-logit vector
  \[
    y = [2.31,\, 2.29,\, 2.10]
  \]
  (winner at index $0$ with $y_0 = 2.31$, runner-up at index $1$ with $y_1 = 2.29$, and initial
  margin $\Delta = y_0 - y_1 = 0.02$) and the perturbed logit vector
  \[
    \tilde{y} = [2.3099,\, 2.3103,\, 2.10].
  \]
  While the top-1 prediction indeed flips from index $0$ to index $1$ (since $2.3103 > 2.3099$),
  the surrounding text states: *"Even though the absolute deviation is only $2\times 10^{-4}$, the
  new winner becomes index 1."*
  In fact, the coordinatewise absolute deviations between $\tilde{y}$ and $y$ are:
  - $|\tilde{y}_0 - y_0| = |2.3099 - 2.31| = 0.0001 = 10^{-4}$,
  - $|\tilde{y}_1 - y_1| = |2.3103 - 2.29| = 0.0203 = 2.03 \times 10^{-2}$,
  - $|\tilde{y}_2 - y_2| = |2.10 - 2.10| = 0$.

  Thus, the perturbation at index $1$ (as well as the $\ell_\infty$ maximum coordinate deviation
  $2.03 \times 10^{-2}$ and the $\ell_2$ Euclidean norm $\|\tilde{y} - y\|_2 =
  \sqrt{0.0001^2 + 0.0203^2} > 2.03 \times 10^{-2}$) is strictly greater than the initial logit
  margin $\Delta = 0.02$ and over $100\times$ larger than $2\times 10^{-4}$. More generally, by the
  triangle inequality, whenever every coordinate perturbation has magnitude strictly below
  $\Delta / 2 = 0.01$ (and in particular at most $2\times 10^{-4}$), no prediction flip from index
  $0$ can occur.
- **Lean counterexample & impossibility theorem**:
  In `Papers/arxiv_2511_00025/GaussianFlipModel.lean`:
  - `Papers.arxiv_2511_00025.appendixC_abs_dev_index1_eq` and
    `Papers.arxiv_2511_00025.appendixC_abs_dev_gt_claimed` verify that
    $|\tilde{y}_1 - y_1| = 0.0203 > 2 \times 10^{-4}$.
  - `Papers.arxiv_2511_00025.no_flip_of_max_abs_dev_lt_half_margin` and
    `Papers.arxiv_2511_00025.appendixC_no_flip_within_claimed_dev` prove that for any perturbed
    vector $z \in \mathbb{R}^3$ satisfying $\max_j |z_j - y_j| \le 2\times 10^{-4}$ around
    $y = [2.31, 2.29, 2.10]$, the argmax remains index $0$.
- **Formalized statement**:
  - For the concrete pair $(y, \tilde{y})$ in Appendix C, the argmax flips from index $0$ to index
    $1$ with initial margin $\Delta = 0.02$, post-flip margin $\tilde{y}_1 - \tilde{y}_0 =
    4\times 10^{-4}$, and maximum coordinatewise deviation $2.03\times 10^{-2}$.
  - Conversely, to illustrate a prediction flip occurring under a perturbation bounded by
    $2\times 10^{-4}$, the initial logit margin $\Delta$ must be smaller than $4\times 10^{-4}$.
    `Papers.arxiv_2511_00025.exists_small_margin_flip_within_claimed_dev` exhibits the repaired
    pair $y' = [2.3001,\, 2.2999,\, 2.10]$ (initial margin $\Delta' = 2\times 10^{-4}$) and
    $\tilde{y}' = [2.29995,\, 2.30005,\, 2.10]$, where every coordinatewise deviation is at most
    $1.5\times 10^{-4} \le 2\times 10^{-4}$ and the argmax flips from index $0$ to index $1$.

## Source & Attribution

- **Title**: *On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication*
- **Author(s)**: Tadisetty Sai Yashwanth (Turilabs)
- **Copyright**: Copyright © 2025 Tadisetty Sai Yashwanth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00025 (`arXiv:2511.00025v1`, submitted 2025-10-26; arXiv math.NA (2025))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2511_00025.lean` and `Papers/arxiv_2511_00025/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2511.00025`.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, equation, analytical derivation, rounding-error bound, and
structural separation theorem in `neurips_2025.tex` (Sections 1–4
and Appendices A–E) is formalized in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses:

- **IEEE-754 Non-Associativity & Matrix-Multiplication Divergence (Sections 1, 2, and 4)**:
  Formalizes IEEE-754 round-to-nearest ties-to-even arithmetic for `bfloat16` ($p = 8$) and `float16`
  ($p = 11$), proves $(a \oplus b) \oplus c \neq a \oplus (b \oplus c)$ on exact binary floats,
  constructs single-input versus batched matrix multiplications that agree in exact real arithmetic
  yet diverge under distinct reduction orders, and derives Higham forward rounding-error bounds.
- **i.i.d. Gaussian Flip-Rate Model & Analytical Derivation (Section 3.1, Appendices A–C, E)**:
  Defines canonical shift-invariant `argmaxFin` and top-two logit margin $\Delta = y_w - y_r$, the
  empirical RMSE noise level $\sigma$, the analytical flip probability
  $P(\text{flip})_{\text{model}} = \Phi(-\Delta / (\sigma\sqrt{2}))$ derived from the multivariate
  Gaussian law $\mathcal{N}(0, \sigma^2 I)$, and the empirical flip rate $P(\text{flip})_{\text{emp}}$,
  proving $P(\text{flip})_{\text{emp}} = 0$ under per-trial coherent shifts.
- **Structured Covariance & Off-Diagonal Correlation Ratio (Section 3.2 and Appendix D)**:
  Formalizes the unbiased $K \times K$ sample covariance matrix $\Sigma$, proving symmetry, positive
  semidefiniteness, shift/scale equivariance, rank-one constant structure under coherent shifts,
  equivalence with the covariance matrix of $\mathcal{N}(0, \Sigma)$, and properties of the
  off-diagonal energy ratio $R_{\text{off}}(\Sigma) \in [0, 1]$ (including $R_{\text{off}} > 0 \implies
  \Sigma \neq \sigma^2 I$ and exact closed forms for rank-one and equicorrelated matrices).
- **Softmax Categorical Laws & Expected Jensen–Shannon Divergence (Sections 3.3 and 4)**:
  Constructs softmax probability measures on $\mathrm{Fin}\,K$, proves joint continuity,
  integrability, the strict $\log 2$ upper bound, Pinsker total-variation bounds, and exact
  vanishing of $E[D_{\mathrm{JS}}]$ if and only if $\tilde{y}$ differs from $y$ by an almost-sure
  uniform constant shift.
- **Joint Hypothesis Separation & Benchmark Realization (Sections 3–4 and Appendix E)**:
  Synthesizes all four evaluation metrics (`empiricalFlipRate`, `modelFlipProb`,
  `empiricalSoftmaxJSDiv`, and `offDiagRatio`) and constructs explicit multi-trial realizations at
  the exact benchmark dimensions ($N = 10{,}000$, $K = 1024$) exhibiting $P(\text{flip})_{\text{emp}}
  = 0$, $0 < P(\text{flip})_{\text{model}} < 1/2$, $0 < E[D_{\mathrm{JS}}] < \log 2$, and
  $0 < R_{\text{off}} < 1$ simultaneously. Empirical NVIDIA GPU hardware measurements reported in
  Section 4 ($\sigma = 1.17\times 10^{-3}$ for `bfloat16`, $5.32\times 10^{-4}$ for `float16`,
  $E[D_{\mathrm{JS}}] = 1.95\times 10^{-7}$ and $3.57\times 10^{-8}$, and $R_{\text{off}} = 9.03\%$
  and $47.22\%$) are experimental observations from PyTorch executions on GPU hardware rather than
  pure mathematical theorems.

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2511.00025`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Sections 1, 2 & 4 (Floating-point non-associativity & matmul reduction order) | `Papers.arxiv_2511_00025.FloatingPointNonAssoc` | `bfloat16Precision`, `float16Precision`, `rnAdd`, `rnMul`, `rnAdd_not_assoc_of_two_le`, `exists_rnAdd_not_assoc_bfloat16`, `exists_rnAdd_not_assoc_float16`, `rnSingleMatVec`, `rnBatchedMatMul`, `exists_single_ne_batched_matmul`, `single_batched_flMatMul_diff_le`, `single_batched_rnMatMul_diff_le` |
| Section 3.1 & Appendices A, B, C, E (Hypothesis 1: i.i.d. Gaussian noise & flip rates) | `Papers.arxiv_2511_00025.GaussianFlipModel` | `argmaxFin`, `runnerUpIndex`, `logitMargin`, `rmseNoiseLevel`, `standardNormalCdf`, `modelFlipProb`, `iidGaussianNoise`, `iidGaussianNoise_diff_law`, `iidGaussianTwoLogitFlipProb_eq_modelFlipProb`, `modelFlipProb_le_iidGaussianFlipProb`, `empiricalFlipRate`, `empiricalFlipRate_eq_zero_of_coherent_shift`, Appendix C analysis |
| Section 3.2 & Appendix D (Hypothesis 2: structured covariance & off-diagonal ratio) | `Papers.arxiv_2511_00025.StructuredCovariance` | `noiseVecs`, `sampleMean`, `sampleCov`, `posSemidef_sampleCov`, `sampleCov_coherent_shift`, `structuredGaussianNoise`, `covMatrix_structuredGaussianNoise`, `covMatrix_empiricalNoiseMeasure_eq`, `offDiagRatio`, `ne_scalar_mul_one_of_offDiagRatio_pos`, `offDiagRatio_coherent_shift`, `offDiagRatio_equicorrelated` |
| Sections 3.3 & 4 (Expected Jensen–Shannon divergence of softmax outputs) | `Papers.arxiv_2511_00025.SoftmaxJSDivergence` | `logitSoftmax`, `softmaxMeasure`, `softmaxJSDiv`, `softmaxJSDiv_lt_log_two`, `softmaxJSDiv_eq_zero_iff`, `softmaxJSDiv_eq_sum`, `tvDist_softmax_sq_le_eight_mul_softmaxJSDiv`, `expectedSoftmaxJSDiv`, `empiricalSoftmaxJSDiv`, `expectedSoftmaxJSDiv_eq_zero_iff_ae_shift` |
| Sections 3–4 & Appendix E (Coherent-shift synthesis & benchmark consistency) | `Papers.arxiv_2511_00025.CoherentNoiseSynthesis` | `hypothesis1_vs_hypothesis2_separation`, `coherent_shift_summary`, `near_coherent_noise_metrics`, `exists_coherent_noise_regime`, `exists_coherent_noise_benchmark_regime`, `higham_matmul_factor_float16_lt_bfloat16`, `offDiagRatio_equicorrelated_benchDout`, `benchmark_matmul_non_invariance_both_precisions` |
| Top-level paper export | `Papers.arxiv_2511_00025` | Re-exports all five paper modules |
