# Adaptive Randomized Tensor Train Rounding Using Khatri–Rao Products (`arXiv:2511.03598`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the tensor-train (TT) rounding algorithms, complexity analyses, and
Khatri–Rao product (KRP) Frobenius-norm concentration theory from *Adaptive Randomized Tensor Train
Rounding Using Khatri–Rao Products*, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Adaptive Randomized Tensor Train Rounding Using Khatri–Rao Products*
- **Author(s)**: Hussam Al Daas, Grey Ballard, Laura Grigori, Mariana Martinez Aguilar, Arvind K.
  Saibaba, Bhisham Dev Verma
- **Copyright**: Copyright © 2026 Hussam Al Daas, Grey Ballard, Laura Grigori, Mariana Martinez
  Aguilar, Arvind K. Saibaba, Bhisham Dev Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03598 (`arXiv:2511.03598v1`); DOI:
  https://doi.org/10.1137/25m181708x; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All formalized definitions, algorithms, deterministic error/exactness identities, complexity bounds,
probabilistic unbiasedness results, and tail concentration inequalities are proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s or extra axioms.

Two aspects of the paper's presentation are handled explicitly as follows:

1. **Adaptive stopping and realized norm-estimate bounds (Algorithms 6 and 11)**: Because the
   modewise `while`-loop basis `Q_k` depends on the realized sketches drawn during earlier
   iterations, `ttRoundingRandOrthKRPAdaptive` and `ttRoundingRandOrthKRPAdaptiveSum` are defined
   deterministically for arbitrary sketch sequences, with exact Pythagorean error identities and
   relative Frobenius-error bounds (`frobeniusNorm_sub_ttRoundingRandOrthKRPAdaptive_le_sqrt_zeta`)
   proved conditional on realized residual-sketch and input-norm accuracy. Meanwhile, unconditional
   unbiasedness and sub-Weibull / exponential tail bounds for both the input TT norm estimator
   (Remark 3.1) and any mode-`k` residual matrix (Section 3.4) are proved directly from Theorem 3.4
   and Corollary 3.5 in [`FrobeniusNormAnalysis.lean`](Papers/arxiv_2511_03598/FrobeniusNormAnalysis.lean).
2. **Empirical experiments (Section 4 and Appendix E)**: Sections 4.1–4.3 and Appendix E report
   empirical MATLAB timing and accuracy experiments (synthetic perturbed TT tensors, a parametric
   Matérn kernel tensor, and a parametric cookie PDE discretization) rather than mathematical
   theorems; these benchmark plots are not modeled as empirical runs, while their mathematical
   quantities (e.g., `compressionRatio`, `Adap-R`, and TT-sum scaling) are formalized cleanly.

Four minor typographical and pseudocode discrepancies observed in the compiled source are documented,
accompanied by compiling counterexamples and repaired formulations, under
[Formalization Notes](#formalization-notes) below.

## Module Map

### Paper Modules (`Papers.arxiv_2511_03598`)

| Module | Source Coverage | Key Formalized Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2511_03598/Defs.lean) | Sec. 2.1–2.3, Eq. `(2.3)` | Core unfoldings (`vertUnfold`, `horizUnfold`), left/right TT orthogonality, prefix/suffix unfoldings, four-factor identity `ttUnfold_eval_eq_four_factors`, thin/economy QR, adjacent-core updates, Eq. `(2.3)` counterexample |
| [`ClassicalRounding.lean`](Papers/arxiv_2511_03598/ClassicalRounding.lean) | Sec. 2.3–2.4, Algs. 1–2, Eq. `(2.5)` | Right-to-left TT orthogonalization (`orthogonalizeRL`), Algorithm 1 (`ttRoundingFixedRank`, `ttRounding`, `ttRoundingFrob`), Algorithm 2 step (`adapRangeFinderStep`), unbiased Gaussian norm/residual estimator `(2.5)` |
| [`PartialContractions.lean`](Papers/arxiv_2511_03598/PartialContractions.lean) | Sec. 3.1–3.2, Alg. 3, Fig. 2, Eq. `(3.4)` | Suffix/prefix KRP partial contractions (`krpPartialContractionsRL`, `krpPartialContractionsLR`), exact/leading flop counts `(3.4)`, single-step projection `orthProjLRStep` & Pythagorean decomposition |
| [`FixedRankRounding.lean`](Papers/arxiv_2511_03598/FixedRankRounding.lean) | Sec. 3.2, Alg. 4, Table 1 | Left-to-right projection sweep (`orthProjLRSweep`), Algorithm 4 (`ttRoundingRandOrthKRP`), total cost `fixRankFlops` & `O(d n r^2 ℓ)` bound, Table 1 RNG comparison |
| [`BaselineRounding.lean`](Papers/arxiv_2511_03598/BaselineRounding.lean) | App. B–C, Algs. 7–9 | Algorithm 7 (`ttRoundingOrthRand`) & Appendix B prose update counterexample, Algorithm 8 (`ttPartialContractionsRL`), Algorithm 9 (`ttRoundingRandOrth`), Gaussian core `1 / √(ℓ_L n_k ℓ_R)` second moment |
| [`AdaptiveRounding.lean`](Papers/arxiv_2511_03598/AdaptiveRounding.lean) | Sec. 3.3, Alg. 5 | Initial/incremental block sizes (`initBlockSize`, `incBlockSize`), suffix KRP append/slice laws, Algorithm 5 (`generateResidualSketch`), width-expansion counterexample, double-QR `expandOrthonormalBasis` |
| [`ClassicalRoundingAccuracy.lean`](Papers/arxiv_2511_03598/ClassicalRoundingAccuracy.lean) | Sec. 2.1, 2.3–2.4, 3.1, Eqs. `(2.4)`, `(3.2)`, Algs. 1–2 | Iterated Kronecker unfoldings (`(2.4)`, `(3.2)`), singular-value tail Pythagorean bound, exactness, `ε ‖X‖_F` accuracy for Algorithm 1, full Algorithm 2 (`adapRangeFinder`), `d = 3` witnesses |
| [`AdaptiveRoundingAlg.lean`](Papers/arxiv_2511_03598/AdaptiveRoundingAlg.lean) | Sec. 3.3, Alg. 6, Rem. 3.1 | Input norm estimator `krpInitialNormEst`, generalized initial-block sweep (`ttRoundingRandOrthKRPAdaptiveWith`), Algorithm 6 (`ttRoundingRandOrthKRPAdaptive`), Pythagorean identity & `√ζ ε nrmx` error bound |
| [`AdapRCompression.lean`](Papers/arxiv_2511_03598/AdapRCompression.lean) | Sec. 3.3, 4.2, Rem. 3.2 | Right-to-left SVD post-compression (`compressRLFromLeftOrth`), `Adap-R` (`ttRoundingAdapR`), relative accuracy bound `(√ζ + √r_max) ε nrmx`, storage `compressionRatio` & monotonicity, `d = 3` witness |
| [`TTSumRounding.lean`](Papers/arxiv_2511_03598/TTSumRounding.lean) | Rem. 3.3, Sec. 4.3, App. D, Algs. 10–11 | Formal TT sum (`formalTTSum`), `maxTTSummandRank`/`maxTTSummandBondRank`, linearity of KRP contractions, Algorithms 10–11 (`generateResidualSketchTTSum`, `ttRoundingRandOrthKRPAdaptiveSum`), index-shift counterexample, `s^3`/`s^2`/`s` flop separation, `d = 3, s = 2` witness |
| [`FrobeniusNormAnalysis.lean`](Papers/arxiv_2511_03598/FrobeniusNormAnalysis.lean) | Sec. 3.3–3.4, Thm. 3.4, Cor. 3.5, Rem. 3.1, Eq. `(3.8)` | Product Gaussian KRP sketch model, unbiasedness, multilinear `L^p` bound `(3.8)`, `ψ_{1/d}` Orlicz norms, Theorem 3.4, Corollary 3.5, Remark 3.1 input-norm & mode-`k` residual-norm guarantees, `d = 3` witness |

### Shared Reusable Prerequisites Added in `PaperLib`

- `PaperLib.LinearAlgebra.Matrix.KhatriRaoCalculus`: column-wise and indexed Khatri–Rao
  product calculus (structural submatrix/commutation laws, rank bounds, orthonormal-column closure,
  Frobenius norm factorizations, multilinear sketch recursion, and `Fin 2` witnesses).
- `PaperLib.Probability.Moments.SubWeibullMomentsExt`: `ψ_α` Orlicz integrability, `L^p` growth
  bounds, converse `ψ_{1/d}` membership from `p^d` moment growth, centering inequality, and
  sharpness witnesses.
- `PaperLib.Probability.Concentration.GaussianMultilinearForm`: decoupled Gaussian multilinear
  `L^p` bounds (`(C_S √p)^d ‖y‖_2`) and second-moment isometries.
- `PaperLib.Probability.Concentration.SubWeibullSum`: symmetrized `L^p` moment bounds and
  exponential tail inequalities (`2 exp(-t)`) for sums of independent zero-mean `ψ_α` random
  variables (`0 < α ≤ 1`), with Rademacher witness and zero-mean counterexample.

## Formalization Notes

The items below document minor typographical and pseudocode discrepancies observed in the compiled
source files of Hussam Al Daas, Grey Ballard, Laura Grigori, Mariana Martinez Aguilar, Arvind K.
Saibaba, and Bhisham Dev Verma, *Adaptive Randomized Tensor Train Rounding Using Khatri–Rao
Products* (`arXiv:2511.03598`, DOI `10.1137/25m181708x`). Each entry cites the exact compiled
source location, provides a compiling Lean 4 counterexample on canonical tensor-train carriers
satisfying the paper's standing hypotheses, and identifies the repaired formalization.

### 1. Index shift in the four-factor TT unfolding identity — Equation `(2.3)`

- **Source location**: `main.tex`, line 123.
- **Source statement**:
  $$\mathbf{X}_{(1:k)} = \left(\mathbf{I}_{n_k} \otimes \mathcal{V}(\mathcal{X}_{1:k-1})\right)\mathcal{V}(\mathcal{X}_k)\mathcal{H}(\mathcal{X}_{k+1})\left(\mathcal{H}(\mathcal{X}_{k+1:d}) \otimes \mathbf{I}_{n_{k+1}}\right).$$
- **Discrepancy**: In the rightmost factor, the core slice range is written $\mathcal{X}_{k+1:d}$
  rather than $\mathcal{X}_{k+2:d}$. By row count, $\mathcal{H}(\mathcal{X}_{k+1:d})$ has
  $r_k$ rows and $n_{k+1} \cdots n_d$ columns, whereas $\mathcal{H}(\mathcal{X}_{k+1})$ has
  $n_{k+1} r_{k+1}$ columns; matching the inner bond dimension $r_{k+1}$ and total column count
  $n_{k+1} \cdots n_d$ requires $\mathcal{H}(\mathcal{X}_{k+2:d}) \otimes \mathbf{I}_{n_{k+1}}$.
- **Counterexample**: [`exists_ttUnfold_ne_unrepaired_four_factors`](Papers/arxiv_2511_03598/Defs.lean#L315-L325) constructs
  a `d = 2`, mode-size `1 × 1`, rank-`(1, 1, 1)` TT tensor `T₀` with cores `1` and `2`
  (`T₀.eval 0 = 2`), for which substituting `suffixHorizUnfold T₀ 1` in place of
  `suffixHorizUnfold T₀ 2` yields `4 ≠ 2`.
- **Repaired formalization**: [`ttUnfold_eval_eq_four_factors`](Papers/arxiv_2511_03598/Defs.lean#L293-L300) proves the
  exact four-factor unfolding identity using `suffixHorizUnfold T (k + 2)`.

### 2. Missing core projection in Appendix B prose

- **Source location**: `main.tex`, line 638 (cf. Algorithm 7,
  `algo/Orthogonalize_then_randomize.tex`, lines 12–13).
- **Source statement**: After finding an orthonormal basis $\mathbf{Q}_k \in \mathbb{R}^{\ell_{k-1} n_k \times \ell_k}$ for $\mathcal{V}(\mathcal{Y}_k)$, the text in Section B writes:
  $$\mathcal{V}(\mathcal{Y}_k) = \mathbf{Q}_k \quad \text{and} \quad \mathcal{H}(\mathcal{Y}_{k+1}) = \mathbf{Q}_k \mathbf{Q}_k^T \mathcal{H}(\mathcal{Y}_{k+1}).$$
- **Discrepancy**: Both dimensions and values require projecting $\mathcal{V}(\mathcal{Y}_k)$ via
  $\mathbf{M}_k = \mathbf{Q}_k^T \mathcal{V}(\mathcal{Y}_k) \in \mathbb{R}^{\ell_k \times r_k}$
  and updating $\mathcal{H}(\mathcal{Y}_{k+1}) \leftarrow (\mathbf{Q}_k^T \mathcal{V}(\mathcal{Y}_k)) \mathcal{H}(\mathcal{Y}_{k+1})$,
  matching Algorithm 7 lines 12–13. The matrix $\mathbf{Q}_k \mathbf{Q}_k^T$ is
  $(\ell_{k-1} n_k) \times (\ell_{k-1} n_k)$, which does not even conform with
  $\mathcal{H}(\mathcal{Y}_{k+1}) \in \mathbb{R}^{r_k \times n_{k+1} r_{k+1}}$ when
  $\ell_k \neq r_k$ or $\ell_{k-1} n_k \neq r_k$, and alters the tensor even when both matrices
  are $1 \times 1$.
- **Counterexample**: [`exists_orthRand_ne_unrepaired_prose_update`](Papers/arxiv_2511_03598/BaselineRounding.lean#L134-L191)
  exhibits a right-orthogonal `d = 2`, mode-size `1 × 1`, rank-`(1, 1, 1)` TT tensor `Y`
  (`Y.eval 0 = 2`) and full-range orthonormal basis `Q₀ = [1]`: the repaired step
  `orthProjLRStep` recovers `Y.eval` exactly, whereas applying `Q₀ * Q₀ᵀ` directly to
  `coreHorizUnfold Y 1` evaluates to `1 ≠ 2`.
- **Repaired formalization**: [`ttRoundingOrthRand`](Papers/arxiv_2511_03598/BaselineRounding.lean#L82-L87) delegates to
  [`orthProjLRSweep`](Papers/arxiv_2511_03598/FixedRankRounding.lean), matching Algorithm 7 lines 12–13 and proving exact
  recovery under full-range sketches in [`eval_ttRoundingOrthRand_eq_of_colRange_le`](Papers/arxiv_2511_03598/BaselineRounding.lean#L118-L129).

### 3. Column-expansion count in residual sketching — Algorithms 5 and 10

- **Source locations**:
  - `algo/ResdSketching.tex`, line 6 (Algorithm 5).
  - `algo/ResdSketching_ttsum.tex`, line 6 (Algorithm 10).
- **Source statement**: Inside the guard $\texttt{col}(\mathbf{W}_{k+1}) < \texttt{col}(\mathbf{Q}) + b$
  (respectively $\texttt{col}(\mathbf{W}_{k+1}^{(1)}) < \texttt{col}(\mathbf{Q}) + b$), both
  algorithms draw fresh Gaussian matrices with $b - \texttt{col}(\mathbf{W}_{k+1})$ (respectively
  $b - \texttt{col}(\mathbf{W}_{k+1}^{(1)})$) columns before slicing columns
  $\texttt{col}(\mathbf{Q}) + 1 : \texttt{col}(\mathbf{Q}) + b$.
- **Discrepancy**: Whenever $b \le \texttt{col}(\mathbf{W}_{k+1}) < \texttt{col}(\mathbf{Q}) + b$
  — including at the very first loop iteration under the paper's default fractions
  $f_{\mathrm{init}} = 0.1$, $f_{\mathrm{inc}} = 0.05$ (`main.tex:308`) — the difference
  $b - \texttt{col}(\mathbf{W}_{k+1})$ is non-positive, and appending it does not bring the
  column count up to $\texttt{col}(\mathbf{Q}) + b$. Appending
  $(\texttt{col}(\mathbf{Q}) + b) - \texttt{col}(\mathbf{W}_{k+1})$ fresh columns brings the
  updated partial contractions to the exact required width $\texttt{col}(\mathbf{Q}) + b$.
- **Counterexample**: [`exists_resdSketching_unrepaired_width_lt`](Papers/arxiv_2511_03598/AdaptiveRounding.lean#L246-L266)
  verifies this for `rBar = 20`, `f_init = 1/10`, `f_inc = 1/20`: `colW = 2`, `colQ = 2`, `b = 1`
  satisfies `colW < colQ + b` (`2 < 3`), yet `(b : ℤ) - (colW : ℤ) = -1 < 0` and both `ℤ`- and
  `ℕ`-truncated updates yield `< 3` columns, whereas `colW + ((colQ + b) - colW) = colQ + b = 3`.
- **Repaired formalization**: [`expandKRPContractions`](Papers/arxiv_2511_03598/AdaptiveRounding.lean#L278-L293),
  [`generateResidualSketch`](Papers/arxiv_2511_03598/AdaptiveRounding.lean#L315-L330), and
  [`generateResidualSketchTTSum`](Papers/arxiv_2511_03598/TTSumRounding.lean#L548-L574) append `(colQ + b) - colW` fresh KRP
  columns whenever `colW < colQ + b`.

### 4. Partial-contraction index shift in TT-sum adaptive rounding — Algorithm 11

- **Source location**: `algo/Adaptive_ttsum.tex`, lines 17 and 25
  (Algorithm 11).
- **Source statement**:
  - Line 17 computes the initial norm-estimation sketch using $\mathcal{V}(\mathcal{Y}_1)$ and
    stacked partial contractions $[\mathbf{W}_1^{(1)}; \dots; \mathbf{W}_1^{(s)}]$.
  - Line 25 computes the mode-$k$ initial sketch using $\mathcal{V}(\mathcal{Y}_k)$ and stacked
    partial contractions $[\mathbf{W}_k^{(1)}(:, 1:b_{\mathrm{init}}^{(k)}); \dots; \mathbf{W}_k^{(s)}(:, 1:b_{\mathrm{init}}^{(k)})]$.
- **Discrepancy**: In Algorithm 11 line 10, `KRP-PartialContractionsRL` returns
  $\{\mathbf{W}_j^{(i)}\}_{j=2}^d$, where each $\mathbf{W}_j^{(i)}$ has
  $r_{j-1}^{(i)}$ rows (0-based `r i j`, matching `H(X_{j:d}^{(i)})`). Meanwhile,
  $\mathcal{V}(\mathcal{Y}_1)$ has $\sum_{i=1}^s r_1^{(i)}$ columns (matching $\mathbf{W}_2^{(i)}$,
  not $\mathbf{W}_1^{(i)}$ which would have $r_0^{(i)} = 1$ row), and at step $k$,
  $\mathcal{V}(\mathcal{Y}_k)$ has $\sum_{i=1}^s r_k^{(i)}$ columns (matching
  $\mathbf{W}_{k+1}^{(i)}$, as in Remark 3.1 / Algorithm 6 / Algorithm 10, not
  $\mathbf{W}_k^{(i)}$ which has $\sum_{i=1}^s r_{k-1}^{(i)}$ rows).
- **Counterexample**: [`exists_adaptive_ttsum_unrepaired_index_mismatch`](Papers/arxiv_2511_03598/TTSumRounding.lean#L526-L540)
  exhibits `d = 3`, `s = 2` summands with rank profiles `![1, 2, 3, 1]` and `![1, 2, 4, 1]` where
  `∑ i, r i 0 = 2 ≠ 4 = ∑ i, r i 1` (line 17) and `∑ i, r i 1 = 4 ≠ 7 = ∑ i, r i 2` (line 25 at
  `k = 2`), while repaired `W_{k+1}^{(i)}` matches `formalTTSumRank r ⟨k + 1, ...⟩`.
- **Repaired formalization**: [`krpInitialNormEst_formalTTSum`](Papers/arxiv_2511_03598/TTSumRounding.lean#L438-L509) uses
  `W₂^{(i)}` and [`ttRoundingRandOrthKRPAdaptiveSum`](Papers/arxiv_2511_03598/TTSumRounding.lean#L822-L836) uses `W_{k+1}^{(i)}`,
  matching Algorithm 6 and Algorithm 10.
