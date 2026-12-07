# Tractable Downfall of Basis Pursuit in Structured Sparse Optimization (`arXiv:2503.19126v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) of Maya V. Marmary and Christian Grussler, *Tractable
Downfall of Basis Pursuit in Structured Sparse Optimization*, proving every compiled definition,
lemma, proposition, theorem, corollary, remark, and concrete example from
`Working_File_arxiv.tex` and its included section files, together with
machine-checked counterexamples and adjusted formulations for six minor source discrepancies documented in
[Formalization Notes](#formalization-notes).

## Formalization Notes

Reference paper: Maya V. Marmary and Christian Grussler, *Tractable Downfall of Basis Pursuit in
Structured Sparse Optimization*, `arXiv:2503.19126v5` (DOI: `https://doi.org/10.1137/25m178122x`,
*SIAM Journal on Control and Optimization*). Line numbers refer to the compiled LaTeX source in
the source archive (`Working_File_arxiv.tex` and its `\input` section files).

All six statement discrepancies below are resolved in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with an explicit disproof/counterexample theorem on
canonical carriers satisfying the paper's standing hypotheses, paired with a sharp amended theorem
and full downstream proofs.

### Statement Discrepancies Resolved with Counterexamples and Repairs

### 1. Wide vs. tall orientation in consecutive-minor sign-consistency criterion (Proposition 2)
- **Compiled source**: `sec_prelim.tex:125–132` (Proposition 2).
- **Note**: Item (i) states $X \in \mathbb{R}^{m \times n}$ with $n \ge m$ (a wide matrix
  when $n > m$) and imposes sign-consistency hypotheses on consecutive $s$-minors of the leading
  $s$ columns $X_{(:, 1:s)}$ ($1 \le s \le m - 1$) together with consecutive $m$-minors of $X$.
  Because $X$ has only $m$ rows while item (i) restricts column subsets to the first $s$ columns,
  a wide matrix with positive leading column and consecutive $m$-minors can still fail
  $\mathrm{SC}_m$ on a non-consecutive column tuple.
- **Machine-checked counterexample**: For $(m, n) = (2, 3)$, the matrix
  `Papers.arxiv_2503_19126.wideConsecutiveCounterexample` (`[[1, -1, -1], [1, 0, -2]]` in
  `Papers/arxiv_2503_19126/UnimodalCompressedSensing.lean`) satisfies both stated conditions with
  strict signs (column 1 entries `1, 1 > 0`, consecutive `2 × 2` minors `1 > 0` and `2 > 0`), yet
  its minor on columns `{1, 3}` is `-1 < 0`, so `¬ wideConsecutiveCounterexample.IsSignConsistent 2`
  (`Papers.arxiv_2503_19126.wideConsecutiveCounterexample_not_isSignConsistent`).
- **Formalization**: Taking the intended tall orientation $X \in \mathbb{R}^{n \times m}$ with
  $n \ge m$ (matching how Proposition 5 invokes the result on
  $X_\ast^\mathsf{T}$ in `sec_appendix.tex:155`) makes the criterion exact in both strict and
  non-strict forms (`Papers.arxiv_2503_19126.isStrictlySignConsistent_tall_iff_consecutive` and
  `Papers.arxiv_2503_19126.isSignConsistent_tall_iff_consecutive`).

### 2. Numerical entry `0.23` vs. `0.21` in Example 1
- **Compiled source**: `sec_main.tex:23–33` (Example 1).
- **Note**: For $V = \mathcal{C}^4(A, b) \in \mathbb{R}^{3 \times 4}$ with
  $A = \mathrm{diag}(0.17, 0.23, 0.4)$ and $b = \mathbf{1}_3$, the text reports
  $\|V_{(:,1:3)}^{-1} V_{(:,\{4\})}\|_{\ell_1} = \|[0.0143, -0.1877, 0.78]\|_{\ell_1} < 1$. In
  exact rational arithmetic, however,
  $V_{(:,1:3)}^{-1} V_{(:,\{4\})} = [391/25000, -1991/10000, 4/5] = [0.01564, -0.1991, 0.8]$, whose
  $\ell_1$ norm is $50737/50000 = 1.01474 > 1$, so the fourth column is not below threshold `1` and
  $u^\ast = [0, 0, 0, 1]^\mathsf{T}$ solves both $(\ell_0)$ and $(\mathrm{BP})$.
- **Machine-checked counterexample**: `Papers.arxiv_2503_19126.exampleSimpleMatrix_inv_mulVec_col_three`,
  `Papers.arxiv_2503_19126.exampleSimpleMatrix_not_col_l1_lt_one`, and
  `Papers.arxiv_2503_19126.exampleSimpleMatrix_counterexample_isBPMinimizer` in
  `Papers/arxiv_2503_19126/SparseRecovery.lean`.
- **Formalization**: Changing the second eigenvalue from `0.23` to `0.21` gives
  `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix` with
  $V_{(:,1:3)}^{-1} V_{(:,\{4\})} = [357/25000, -1877/10000, 39/50] = [0.01428, -0.1877, 0.78]$
  and $\ell_1$ norm $49099/50000 = 0.98198 < 1$, yielding unique $\ell_0$-optimality and $(\mathrm{BP})$
  failure for $u^\ast = [0, 0, 0, 1]^\mathsf{T}$
  (`Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix_inv_mulVec_col_three`,
  `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix_pinv_col_l1_lt_one`,
  `Papers.arxiv_2503_19126.exampleSimpleRepairedMatrix_unique_l0_not_bp`).

### 3. Positive-pole 3rd-order Hankel Example 2 vs. oscillatory realization
- **Compiled source**: `sec_main.tex:56–58` (Example 2, referencing Figure 3 and `p_multi_mode.txt`).
- **Note**: For $G(z) = \frac{1}{(z - 0.8)(z - 0.5)(z - 0.1)}$ and **any** realization
  $(A, b, c)$ (minimal or non-minimal, of arbitrary state dimension $d$) with $N \ge 20$, the
  Hankel matrix $V = H_{5, N}(A, b, c) = \mathcal{O}^5(A, c)\mathcal{C}^N(A, b)$ is uniquely
  determined by the impulse response of $G(z)$, and the profile $p$ is unimodal: $p_{10} =
  1.02234131 > 1$, $p_{11} = 0.82754101 < 1$, and $p_k < 1$ for every $k \in \{11, \dots, N\}$
  (rather than having multiple local extrema and returning above $1$ on $12 \le k \le 16$ as
  plotted in `p_multi_mode.txt`).
- **Machine-checked counterexample and invariance**:
  `Papers.arxiv_2503_19126.ltiImpulseResponse_eq_of_transferFunction_eventually_eq`,
  `Papers.arxiv_2503_19126.exampleHankelPos_all_realizations_unimodal_and_threshold`, and
  `Papers.arxiv_2503_19126.exampleHankelPos_unimodal_and_threshold` in
  `Papers/arxiv_2503_19126/HankelExamples.lean`.
- **Oscillatory realization witness**: Replacing the pole $+0.8$ by $-0.8$ (together with $+0.5$ and
  $+0.9$, i.e., $G_{\mathrm{osc}}(z) = \frac{1}{(z + 0.8)(z - 0.5)(z - 0.9)}$) produces genuine
  non-unimodality and multiple crossings of `1` ($p_9 < 1 < p_{10}$ and $p_{11} < 1$ in `1`-based
  indexing), verified in `Papers.arxiv_2503_19126.exampleHankelOsc_not_unimodal_and_crossings`.

### 4. Unsigned sum $|\mathbf{1}_r^\mathsf{T} V_{(:,(1:r))}^\dagger V_{(:,\{r+k\})}|$ in Corollary 1
- **Compiled source**: `sec_main.tex:155` (Corollary 1).
- **Note**: The statement defines $p(k):= |\mathbf{1}_r^\mathsf{T} V_{(:,(1:r))}^\dagger
  V_{(:,\{r+k\})}|$ without either the signed anti-diagonal factor $K_r$ from Theorem 3 (used
  in the proof at `sec_appendix.tex:128–130`) or componentwise absolute values. Even for $m = 2$,
  $A = \mathrm{diag}(3/2, 2)$, $b = [1, 1]^\mathsf{T}$, and $T = I_2$, the literal formula produces
  $p(1) = 1/2$, $p(2) = 5/4$, $p(3) = 47/8$, where $(5/4)^2 = 25/16 < 47/16 = (1/2)(47/8)$, so
  literal $p$ fails log-concavity.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_19126.not_isLogConcaveSeq_literal_transform_counterexample` in
  `Papers/arxiv_2503_19126/TransformHankel.lean`.
- **Formalization**: Both $\|V_{(:,(1:r))}^\dagger V_{(:,\{r+k\})}\|_{\ell_1}$
  (`Papers.arxiv_2503_19126.isLogConcaveSeq_vecL1Norm_pinv_mul_extControllabilityMatrix`) and
  $|(K_r \mathbf{1}_r)^\mathsf{T} V_{(:,(1:r))}^\dagger V_{(:,\{r+k\})}|$
  (`Papers.arxiv_2503_19126.isLogConcaveSeq_abs_signedOnes_dot_pinv_mul_extControllabilityMatrix`)
  are log-concave for every invertible $T \in \mathbb{R}^{m \times m}$, and yield the observable
  Hankel matrix consequences (`Papers.arxiv_2503_19126.isLogConcaveSeq_vecL1Norm_pinv_ltiHankelMatrix`,
  `Papers.arxiv_2503_19126.isUnimodalFin_pinvColL1Vec_ltiHankelMatrix`).

### 5. Closed-interval endpoints in strict Wronskian collocation (Proposition 5)
- **Compiled source**: `sec_main.tex:207–223` (Proposition 5).
- **Note**: The proposition allows closed-interval sampling nodes $a \le t_1 < \dots < t_m \le b$
  for both $\mathrm{SC}_m$ and strict $\mathrm{SSC}_m$ under Wronskian assumptions on the open
  interval $(a, b)$. On the monomial dictionary $(1, t, t^2, t^3)$ over $(a, b) = (0, 1)$, all
  consecutive Wronskian minors are strictly positive on $(0, 1)$, yet at the boundary-touching
  nodes $t = (0, 1/2, 1)$ the $3 \times 3$ minor on rows $\{2, 3, 4\}$ vanishes, so the collocation
  matrix lies in $\mathrm{SC}_3$ but not $\mathrm{SSC}_3$.
- **Machine-checked counterexample**: `Papers.arxiv_2503_19126.closedSimplexStrictSSCCounterexample`
  in `Papers/arxiv_2503_19126/UnimodalCompressedSensing.lean`.
- **Formalization**: Strict $\mathrm{SSC}_m$ holds for all open-interval nodes
  $a < t_1 < \dots < t_m < b$ (`Papers.arxiv_2503_19126.isStrictlySignConsistent_collocation_of_wronskian`,
  `Papers.arxiv_2503_19126.isStrictlySignConsistent_rowForwardDiff_collocation_of_wronskian`), and
  non-strict $\mathrm{SC}_m$ extends to closed-interval nodes $a \le t_1 < \dots < t_m \le b$
  whenever each $f_j$ is continuous on $[a, b]$
  (`Papers.arxiv_2503_19126.isSignConsistent_collocation_of_wronskian_Icc`,
  `Papers.arxiv_2503_19126.isSignConsistent_rowForwardDiff_collocation_of_wronskian_Icc`).

### 6. Minor value at `{1, 2, 3, 7}` vs. `{1, 2, 3, 6}` in Example 6
- **Compiled source**: `sec_main.tex:259` (Example 6).
- **Note**: For the $4 \times 11$ degree-10 Bernstein sampling matrix $V$, the text writes
  $\det(\Delta(V^\mathsf{T})_{(\{1,2,3,7\},:)}) = -1.9686 \cdot 10^{-5}$. In exact rational arithmetic,
  the `1`-indexed row selection `{1, 2, 3, 7}` (`0`-indexed `![0, 1, 2, 6]`) has determinant
  $-656865623760122133 / 23841857910156250000000 \approx -2.7551 \cdot 10^{-5} < 0$, whereas the
  magnitude $1.9686 \cdot 10^{-5}$ belongs to the `{1, 2, 3, 6}` minor (`0`-indexed `![0, 1, 2, 5]`),
  whose exact value is $+4693488923942959581 / 238418579101562500000000 \approx +1.9686 \cdot 10^{-5} > 0$.
- **Machine-checked verification**: `Papers.arxiv_2503_19126.det_rowForwardDiff_bernsteinSampleMatrix_leading`
  (`≈ +9.3076 × 10⁻⁵`), `Papers.arxiv_2503_19126.det_rowForwardDiff_bernsteinSampleMatrix_0125`,
  `Papers.arxiv_2503_19126.det_rowForwardDiff_bernsteinSampleMatrix_0126`, and
  `Papers.arxiv_2503_19126.not_isSignConsistent_rowForwardDiff_bernsteinSampleMatrix` in
  `Papers/arxiv_2503_19126/BernsteinExamples.lean`. The qualitative conclusion $\Delta(V^\mathsf{T})
  \notin \mathrm{SC}_4$ and unimodality of $p$ (`Papers.arxiv_2503_19126.isUnimodalFin_pinvColL1Vec_bernsteinSampleMatrix`)
  hold unchanged.

### Minor Typesetting and Ancillary Plot Notes

- `sec_main.tex:212`: the $(2, m)$ entry of $X_\ast^\mathsf{T}(t)$ prints $f_1^{(m-1)}(t)$ instead of
  $f_2^{(m-1)}(t)$ (formalized correctly in `Matrix.wronskianRect`).
- `sec_main.tex:242–243`: consecutive $2 \times 2$ and $3 \times 3$ submatrix indices in the
  confluent Vandermonde monomial example (Example 5) are repeated (`(2:3),(1:2)` and `(1:3),(1:3)`); the
  intended consecutive minors $1, t^2, t^4$ and $2, 2t^3$ are proved in
  `Papers.arxiv_2503_19126.monomial4Wronskian_det_two` and
  `Papers.arxiv_2503_19126.monomial4Wronskian_det_three`.
- `sec_appendix.tex:5`: $\beta^\ast \in \mathbb{R}^{mk}$ (typographical `k` for $\mathbb{R}^m$),
  and `sec_appendix.tex:117–120`: the determinant formula for $KR_{(\{l_1, l_2\}, :)}$ prints
  `1 if l_1 = -1 - \sum_{i=1}^m a_i` where `l_1 = 1` gives value $-1 - \sum_{i=1}^m a_i$ (proved in
  `Papers.arxiv_2503_19126.isLogConcaveSeq_ltiTailSumSeq`).
- `sec_appendix.tex:84`: the last row of the reversed companion matrix uses sign offsets that match
  writing $\det(sI - \tilde{A}) = s^m - a_{m-1}s^{m-1} - \dots - (-1)^{m-1}a_0$ with all $a_j \ge 0$
  (established directly via Vieta signs in
  `Papers.arxiv_2503_19126.signed_charpoly_coeff_nonneg_of_isControllableVec_of_isSignConsistent`
  and `Papers.arxiv_2503_19126.isLogConcaveSeq_ltiCoordSeq`).
- `sec_intro.tex:54,63` (Figure 1 and `u_2.txt`): the data file `u_2.txt` has 5
  nonzero entries (whereas the caption states "twice as many" relative to the 2 nonzeros of `u_1.txt`).
- `sec_example.tex:47,57` (`unimodal_vector_v1.txt`): entry `k = 4` prints `9.9999998e-01` due to
  numerical solver/matrix-inversion precision whereas exact arithmetic gives `p_4 = 1`, and the
  discussion notes a solver thresholding tolerance of `5e-8` for Case (I) of Section 4.

## Source & Attribution

- **Title**: *Tractable Downfall of Basis Pursuit in Structured Sparse Optimization*
- **Authors**: Maya V. Marmary, Christian Grussler
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication (zero copyright retained by the authors under CC0).
- **Source**: <https://arxiv.org/abs/2503.19126> (`arXiv:2503.19126v5`, compiled from
  `Working_File_arxiv.tex`; DOI:
  <https://doi.org/10.1137/25m178122x>, published in *SIAM Journal on Control and Optimization*).
- **Source Paper License**: CC0 1.0 Universal (<https://creativecommons.org/publicdomain/zero/1.0/>;
  legalcode: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: The underlying source and this formalization are provided as-is
  without warranties of any kind pursuant to Section 4(b) of CC0 1.0
  (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2503_19126.lean`,
  `Papers/arxiv_2503_19126/*.lean`, supporting `PaperLib/Analysis/TotalPositivity/*.lean`
  modules, and `README.md`) constitute an AI-generated Lean 4 formalization adapted
  from the preprint. No endorsement by or affiliation with the original authors is implied.

## Scope

- **Axiom footprint**: Every declaration in `Papers.arxiv_2503_19126` and its five newly added
  `PaperLib.Analysis.TotalPositivity.*` dependency modules depends **only on standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no custom axioms, no megatheorems, and
  no open-conjecture hypotheses.
- **Namespace isolation**: All paper definitions, lemmas, theorems, and examples live strictly inside
  `namespace Papers.arxiv_2503_19126` (with internal helpers marked `private`).
- **Formalization notes**: All six compiled-source discrepancies (wide vs. tall orientation in
  Proposition 2, `0.23` vs. `0.21` in Example 1, positive-pole vs. oscillatory-pole
  Hankel behavior in Example 2, missing `K_r` / `ℓ_1` norm in Corollary 1,
  open- vs. closed-interval nodes in Proposition 5, and exact minor value in
  Example 6) are proved via concrete counterexample theorems and paired with sharp
  amended theorems and full downstream proofs; see [Formalization Notes](#formalization-notes).

## Supporting Libraries and Module Map

### Reused Upstream Foundations

- `PaperLib.Analysis.TotalPositivity.Basic`: square/rectangular total positivity and total
  nonnegativity predicates (`IsTotallyPositiveOfOrder`, `IsTotallyPositive`,
  `IsTotallyNonnegOfOrder`, `IsTotallyNonnegRect`).
- Newly added `PaperLib.Analysis.TotalPositivity.*` leaves:
  - `CompoundMatrix`: `Matrix.rectCompoundMatrix`, `Matrix.IsSignConsistent` (`SC_k`),
    `Matrix.IsStrictlySignConsistent` (`SSC_k`), Peña's `Matrix.signedAntidiag` (`K_m`),
    `Matrix.rowForwardDiff` / `Matrix.vecForwardDiff`, `Matrix.signVariation`, and
    `Matrix.IsVariationBounding` (`VB_k`).
  - `PenaBlock`: `Matrix.penaBlockMatrix` and Peña's `(S)SC_m ↔ (S)TP` block characterization.
  - `SignConsistency`: multiplicative compound closure, rank/column-independence criteria,
    Moore–Penrose `(S)SC_m` duality, Karlin's consecutive-minor criteria, and rectangular Vandermonde
    `(S)TP` theorems.
  - `VariationBounding`: alternating-subsequence and topological sign-variation theory, unimodality
    characterization via `vecForwardDiff`, and Karlin's `VB_{k-1} ↔ SC_k` theorem.
  - `Wronskian`: `Matrix.collocationMatrix`, `Matrix.wronskianRect`, Sylvester and Bézout–Cauchy
    identities, and open/closed-simplex Wronskian `(S)SC_m` criteria.
- Additional canonical carriers: `PaperLib.LinearAlgebra.KalmanObservability.Decomposition`,
  `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`,
  `PaperLib.Order.Monotone.UnimodalSequence`,
  `PaperLib.Combinatorics.Enumerative.LogConcaveSeq`,
  `PaperLib.RingTheory.CompleteSymmetric.Basic`,
  `PaperLib.Combinatorics.MatroidHodge.LogConcave`, `TauCeti.LinearAlgebra.Matrix.Rank`, and
  `Mathlib.RingTheory.Polynomial.Bernstein`.

### Paper Modules (`Papers/arxiv_2503_19126/`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2503_19126.lean](Papers/arxiv_2503_19126/) | Top-level export of all 11 modules | Re-exports `Papers.arxiv_2503_19126.*` |
| [SparseDuality.lean](Papers/arxiv_2503_19126/SparseDuality.lean) | $(\ell_0)$, $(\mathrm{BP})$, Proposition 1 | `vecL0Count`, `vecL1Norm`, `IsL0Minimizer`, `IsBPMinimizer`, `dual_approx_min_eq_max`, `isBPMinimizer_iff_exists_dual_aligned` |
| [SparseRecovery.lean](Papers/arxiv_2503_19126/SparseRecovery.lean) | Theorem 1, Eq. (6), Remark 1, Proposition 4, Remark 2, Example 1 | `pinvColL1Vec`, `not_isBPMinimizer_of_pinv_col_l1_lt_one`, `isBPMinimizer_iff_pruned_of_pinvColL1Vec_lt_one`, `unique_isL0Minimizer_of_vecL0Count_le_half`, `exampleSimpleMatrix*`, `exampleSimpleRepairedMatrix*` |
| [LTISystems.lean](Papers/arxiv_2503_19126/LTISystems.lean) | Eqs. (1)–(4), Lemma 1 / Hankel bridges | `extControllabilityMatrix`, `infControllabilityMatrix`, `extObservabilityMatrix`, `ltiHankelMatrix`, `IsControllableVec`, `IsObservableVec`, `IsMinimalRealization`, `isFuelOptimalControl_iff_isL0Minimizer`, `isFuelBPControl_iff_isBPMinimizer` |
| [SystemCharPoly.lean](Papers/arxiv_2503_19126/SystemCharPoly.lean) | Theorem 2, Example 3 (uncontrollable projection) | `infControllabilityRank`, `not_isBPMinimizer_extControllabilityMatrix_of_sum_abs_charpoly_coeff_lt_one`, `isBPMinimizer_forall_l0_iff_eq_of_isControllableVec`, `exampleUncontrollableA` |
| [SystemSpectrum.lean](Papers/arxiv_2503_19126/SystemSpectrum.lean) | Lemma 4, Lemma 5, spectral decay | `spectrum_complex_of_isControllableVec_of_isSignConsistent`, `signed_charpoly_coeff_nonneg_of_isControllableVec_of_isSignConsistent`, `isSignConsistent_pinv_iff_of_rank_eq`, `tendsto_zero_of_annihilated_by_monic_roots_norm_lt_one` |
| [SystemLogConcave.lean](Papers/arxiv_2503_19126/SystemLogConcave.lean) | Theorem 3 and $\sigma(A) \subset [0, 1)$ tail decay | `ltiCoordSeq`, `ltiTailSumSeq`, `isLogConcaveSeq_ltiCoordSeq`, `isLogConcaveSeq_ltiTailSumSeq`, `isUnimodalFin_pinvColL1Vec_extControllabilityMatrix`, `exists_pinvColL1Vec_lt_one_of_isControllableVec_of_spectrum_subset_Ico` |
| [TransformHankel.lean](Papers/arxiv_2503_19126/TransformHankel.lean) | Remark 3 (`completeHomogSymm`), Corollary 1, observable Hankel matrices | `completeHomogSymm`, `isLogConcaveSeq_completeHomogSymm`, `not_isLogConcaveSeq_literal_transform_counterexample`, `isLogConcaveSeq_vecL1Norm_pinv_mul_extControllabilityMatrix`, `isLogConcaveSeq_vecL1Norm_pinv_ltiHankelMatrix`, `isUnimodalFin_pinvColL1Vec_ltiHankelMatrix` |
| [UnimodalCompressedSensing.lean](Papers/arxiv_2503_19126/UnimodalCompressedSensing.lean) | Lemmas 1–3, Propositions 2–3, Theorem 4, Remarks 4–5, Proposition 5, Example 5, monomial/exp dictionaries | `wideConsecutiveCounterexample_not_isSignConsistent`, `isSignConsistent_tall_iff_consecutive`, `isUnimodalFin_pinvColL1Vec`, `isUnimodalFin_pinvColL1Vec_of_isSignConsistent`, `isL0Minimizer_mul_diagonal_iff`, `isStrictlySignConsistent_collocation_of_wronskian`, `closedSimplexStrictSSCCounterexample`, `isStrictlySignConsistent_monomial_collocation`, `isUnimodalFin_exp_collocation_pinvColL1Vec` |
| [HankelExamples.lean](Papers/arxiv_2503_19126/HankelExamples.lean) | Example 2 and Example 4 (`3 × 6` non-square Hankel) | `ltiImpulseResponse_eq_of_transferFunction_eventually_eq`, `exampleHankelPos_all_realizations_unimodal_and_threshold`, `exampleHankelOsc_not_unimodal_and_crossings`, `exampleRectHankelMatrix`, `isTotallyPositive_exampleRectHankelMatrix`, `isUnimodalFin_pinvColL1Vec_exampleRectHankelMatrix` |
| [BernsteinExamples.lean](Papers/arxiv_2503_19126/BernsteinExamples.lean) | Example 6 (`4 × 11` degree-10 Bernstein sampling) | `bernsteinSampleMatrix`, `det_rowForwardDiff_bernsteinSampleMatrix_leading`, `det_rowForwardDiff_bernsteinSampleMatrix_0125`, `det_rowForwardDiff_bernsteinSampleMatrix_0126`, `not_isSignConsistent_rowForwardDiff_bernsteinSampleMatrix`, `isUnimodalFin_pinvColL1Vec_bernsteinSampleMatrix` |
| [FuelControlExamples.lean](Papers/arxiv_2503_19126/FuelControlExamples.lean) | Section 4 (Cases (I) and (II), Figure 1) | `extControllabilityMatrix_inv_mulVec_perm`, `fuelControlFast_unimodal_and_tail_lt_one`, `fuelControlFastXi_unique`, `fuelControlFast_unique_optimal_not_bp`, `fuelControlSlow_col_five_gt_one` |

## Ancillary Numerical Data and Figure Notes

The ancillary `.txt` data files used by the TikZ/pgfplots figures in the source archive
were inspected alongside the compiled figures:

- `u_1.txt` matches the exact unique fuel-optimal control `fuelControlFastUStar`
  (`u(0) = 1`, `u(9) = -1`, zero elsewhere) for Case (II) of Section 4.
- `u_2.txt` records 5 nonzero Basis Pursuit entries (whereas the caption of Figure 1
  in `sec_intro.tex:63` describes it as having "twice as many" nonzeros as `u_1.txt`).
- `unimodal_vector_v1.txt` prints `9.9999998e-01` at `k = 4` due to numerical matrix-inversion
  rounding (`p_1 = ... = p_5 = 1` in exact arithmetic), and `sec_example.tex:57` reports a
  numerical solver thresholding tolerance of `5e-8` for Case (I) of Section 4.
- `p_multi_mode.txt` reflects an oscillatory realization rather than the strictly positive-pole
  transfer function `G(z)` printed in Example 2 (both cases are proved in full in
  [HankelExamples.lean](Papers/arxiv_2503_19126/HankelExamples.lean)).

## Building and Verification

From the repository root:

```bash
lake build \
  PaperLib.Analysis.TotalPositivity.{CompoundMatrix,PenaBlock,SignConsistency,VariationBounding,Wronskian}
lake exe runLinter --no-build \
  PaperLib.Analysis.TotalPositivity.{CompoundMatrix,PenaBlock,SignConsistency,VariationBounding,Wronskian}
lake exe axioms --module Papers.arxiv_2503_19126
```
