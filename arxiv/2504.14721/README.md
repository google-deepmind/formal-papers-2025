# Formalization of *Data-driven model order reduction for T-Product-Based dynamical systems* (`arXiv:2504.14721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical theory from
Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao, Anqi Dong, Ren Wang, and Can Chen, *"Data-driven model
order reduction for T-Product-Based dynamical systems"* (`arXiv:2504.14721v1`).

All definitions, propositions, lemmas, algorithms, complexity/parameter-count comparisons, and
explicit errata counterexamples are proved inside `namespace Papers.arxiv_2504_14721` strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Data-driven model order reduction for T-Product-Based dynamical systems*
- **Author(s)**: Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao, Anqi Dong, Ren Wang, Can Chen
- **Copyright**: Copyright © 2025 Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao, Anqi Dong, Ren Wang, Can Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14721 (`arXiv:2504.14721v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

- **Section II (Preliminaries)**: Third-order tensor T-product algebra, block circulant operator
  `bcirc` ($\xi$) and `unfold`/`fold` ($\mu, \mu^{-1}$), T-identity, T-transpose, T-inverse,
  T-orthogonality, row/column/block tensors, F-diagonal and F-rectangle-diagonal tensors, Kronecker
  DFT diagonalization, complex and real T-SVD / T-EVD existence, non-diagonality of
  `bcirc S` (`exists_isFDiag_not_isDiag_bcirc`), and discrete-time LTI/TPDS state-output models
  (Eqs. (4)–(6)).
- **Section III-A (T-BT)**: Controllability and observability Gramians (Definition 9, Eq. (7)),
  Fourier spectral criteria (Proposition 1), T-Lyapunov equations (Proposition 2, Eq. (8)),
  frequency-block decoupling with conjugate-transpose repair and `IsMode3Even` recovery
  (Corollary 3), real PSD/PD Gramian factorizations, T-Balanced Truncation (Algorithm 1,
  Eqs. (9)–(10)), parameter and complexity comparisons (Remarks 1–2), TPDS Schur stability, transfer
  function $\mathscr{G}(z)$ and $\mathcal{H}_\infty$ norm decoupling (Definitions 10–11,
  Eqs. (11)–(12)), full and truncated T-BT stability, controllability, and observability
  preservation (`SimilarityBalancing.lean`, `TruncatedPreservation.lean`), and the T-BT
  $\mathcal{H}_\infty$ error bound (Proposition 4, Eq. (13), proved via our self-contained
  formalization of the Al-Saggaf–Franklin discrete-time BT bound).
- **Section III-B (T-BPOD)**: Forward/adjoint impulse snapshot tensors, empirical Gramian
  convergence, unfolded-LTI permutation compatibility (Lemma 5), adjoint TPDS (Eq. (14)), T-BPOD
  (Algorithm 2), and parameter/complexity comparisons (Remarks 3–4).
- **Section III-C (T-ERA)**: Markov parameters, generalized Hankel tensors and block
  factorizations, unfolded-LTI Hankel permutation equivalence, Algorithm 3 (T-ERA, Eq. (15)), exact
  Ho–Kalman recovery of Markov parameters, transfer functions, stability, controllability,
  observability, and $\mathcal{H}_\infty$ norms, plus parameter/complexity bounds (Remarks 5–6).
- **Section IV (Numerical Examples & Verification)**: Relative $\mathcal{H}_\infty$ error metric
  (`tpdsRelativeHInftyError`), exact zero-error T-ERA theorem, verification of the synthetic
  image-data parameter counts in Table IV (`tableIV_image_param_counts`), and an explicit
  non-mode-3-even, Schur-stable, controllable, observable TPDS witness demonstrating joint
  non-vacuity and exact T-ERA recovery (`witnessTPDS_hankel_tsvd_and_tera_recovery`). Tables I–III
  and Figure 1 report empirical MATLAB runtime, memory, and plot curves on random systems and
  21-frame synthetic image data; their underlying parameter-count, complexity, and relative-error
  definitions are formalized.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`../arxiv-2504.14721.lean`](Papers/arxiv_2504_14721/) | Umbrella module re-exporting all eleven leaf modules |
| [`TProductAlgebra.lean`](Papers/arxiv_2504_14721/TProductAlgebra.lean) | T-product algebra, Kronecker DFT, complex T-SVD/T-EVD, LTI/TPDS models |
| [`GramiansAndLyapunov.lean`](Papers/arxiv_2504_14721/GramiansAndLyapunov.lean) | Def. 9, Prop. 1, Prop. 2, Cor. 3 (Hermitian repair, `IsMode3Even`, counterexample) |
| [`RealTSVD.lean`](Papers/arxiv_2504_14721/RealTSVD.lean) | Conjugate-symmetric real DFT, real T-SVD existence, real F-diagonal square roots & PSD/PD factors |
| [`TBTAlgorithmAndNorms.lean`](Papers/arxiv_2504_14721/TBTAlgorithmAndNorms.lean) | Alg. 1, Eqs. (9)–(10), Remarks 1–2, TPDS Schur stability, Defs. 10–11 |
| [`DiscreteBTBound.lean`](Papers/arxiv_2504_14721/DiscreteBTBound.lean) | Complex Schur stability, Schur-complement Lyapunov inequalities, Al-Saggaf–Franklin BT bound |
| [`SimilarityBalancing.lean`](Papers/arxiv_2504_14721/SimilarityBalancing.lean) | TPDS similarity invariance, full-order T-BT balancing & preservation properties |
| [`BalancedTruncation.lean`](Papers/arxiv_2504_14721/BalancedTruncation.lean) | Truncated stability, Stein uniqueness, Prop. 4 $\mathcal{H}_\infty$ bound, Prop. 4 proof errata witnesses |
| [`TruncatedPreservation.lean`](Papers/arxiv_2504_14721/TruncatedPreservation.lean) | Pernebo–Silverman truncated T-BT controllability/observability preservation & equal-HSV counterexamples |
| [`TBPOD.lean`](Papers/arxiv_2504_14721/TBPOD.lean) | Empirical Gramians, Lemma 5, Eq. (14), Alg. 2 (T-BPOD), Remarks 3–4 |
| [`TERA.lean`](Papers/arxiv_2504_14721/TERA.lean) | Generalized Hankel tensors, unfolded-LTI compatibility, Alg. 3 (Eq. (15)), exact recovery |
| [`NumericalExamples.lean`](Papers/arxiv_2504_14721/NumericalExamples.lean) | Remarks 5–6, relative $\mathcal{H}_\infty$ error, Table IV counts, `witnessTPDS` non-vacuity |

## Source Mathematical Discrepancies

Four mathematical discrepancies identified in the source arguments of `arXiv:2504.14721v1` have
been paired with explicit counterexample theorems under standard Lean axioms and repaired in full;
see [Formalization Notes](#formalization-notes) for details:

1. **Corollary 3 (`manuscript.tex:333-355`)**: Decoupled frequency-domain Lyapunov equations require
   the Hermitian conjugate transpose $(\cdot)^*$ rather than the unconjugated transpose
   $(\cdot)^\top$ unless the tensors are `IsMode3Even`
   (`Papers.arxiv_2504_14721.exists_real_tpds_ctrlGramian_not_unconjugated_fourier_lyapunov`).
2. **Truncated T-BT Controllability/Observability Preservation (`manuscript.tex:384`)**: Unconditional
   preservation holds for full-order balancing ($r = n$), whereas truncated T-BT ($r < n$) requires
   strict separation between retained and truncated Hankel singular values
   (`Papers.arxiv_2504_14721.exists_tbtReduce_trunc_not_controllable_of_equal_hsv`,
   `Papers.arxiv_2504_14721.exists_tbtReduce_trunc_not_observable_of_equal_hsv`).
3. **Proof of Proposition 4 (`manuscript.tex:445`)**: The full balancing inverse formula omits the
   outer T-transpose on $\mathscr{Q}$
   (`Papers.arxiv_2504_14721.exists_full_balance_inv_formula_missing_transpose_false`).
4. **Proof of Proposition 4 (`manuscript.tex:488-496`)**: On $|z| = 1$, the Schur-complement blocks
   $\hat{\mathscr{A}}(z), \hat{\mathscr{B}}(z), \hat{\mathscr{C}}(z)$ are generally complex-valued
   and satisfy conjugate-transpose Lyapunov PSD inequalities rather than real unconjugated equations
   (`Papers.arxiv_2504_14721.exists_schur_complement_nonreal_and_not_unconjugated_lyapunov`).

## Source Notation & Typographical Clarifications

In addition to the four items in [Formalization Notes](#formalization-notes), the compiled source contains several
harmless typographical or notation slips reconciled directly in the corresponding modules:

- **Definition 4 (`manuscript.tex:134`)**: $\mathscr{A}^{-1}$ is printed in
  $\mathbb{R}^{n \times n \times r}$ instead of $\mathbb{R}^{n \times n \times s}$ (`tInv`).
- **Definition 7 (`manuscript.tex:155`)**: Eq. (2) prints
  $\mathscr{A} = \mathscr{U} \circledast \mathscr{S} \circledast \mathscr{U}^\top$, while line 157
  and the Fourier construction use $\mathscr{V}^\top$ (`IsTSVD`).
- **Fourier transform formulas (`manuscript.tex:165, 338`)**: $\mathbf{I}_r \in \mathbb{R}^{s \times s}$
  is printed for $\mathbf{I}_s$, and $\mathbf{F}_n$ is printed for $\mathbf{F}_s$ in Corollary 3
  (`dft_kronecker_bcirc_mul_conjTranspose`).
- **Algorithm 1 Step 7 (`manuscript.tex:400`) & Algorithm 2 Step 7 (`manuscript.tex:569`)**: both
  pseudocode blocks omit the transpose on $\mathscr{Q}$ in $\mathscr{B}_{\text{red}} = \mathscr{Q}^\top
  \circledast \mathscr{B}$ contrary to Eq. (10) (`manuscript.tex:378`, `tbtReduce`).
- **Algorithm 2 Step 2 (`manuscript.tex:562`)**: prints
  $\mathscr{X}^{(j)} = [\mathscr{X}_0\ \mathscr{X}_1\ \cdots\ \mathscr{X}_T]$, omitting the
  channel superscript $(j)$ present in lines 522–526 (`channelInputSnapshot`).
- **Definition 10 (`manuscript.tex:424`)**: writes $\mathscr{G}(z) \in \mathbb{R}^{l \times m \times s}$
  for complex $z \in \mathbb{C}$, whereas $\mathscr{G}(z) \in \mathbb{C}^{l \times m \times s}$
  (`tpdsTransferFun`).
- **Remark 3 (`manuscript.tex:590-592`)**: prints `"T-TB"` for `"T-BT"` and omits the factor $s$ in
  $\hat{r}^2 + \hat{r}m + \hat{r}l$ relative to $\hat{r}^2 + \hat{r}(ms) + \hat{r}(ls)$ (both bounds
  hold and are proved in `TBPOD.lean`).
- **Remarks 4 & 6 (`manuscript.tex:596-605, 700-706`)**: complexity bounds write $T, L$ for snapshot
  counts $T + 1, L + 1$, and Remark 4 writes $nm^2T^2s$ in the T-BPOD summary while using
  $nm^2Ts$ in the itemized step and BPOD formula (both versions are bounded in `TBPOD.lean`).

## Formalization Notes

### Mathematical Statement Discrepancies and Repairs (`arXiv:2504.14721v1`)

All formalizations, repairs, and explicit counterexample theorems below are verified in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2504_14721`. Purely typographical printing differences (such as duplicated symbols or
index labels in algorithms and remarks) are cataloged separately in [`README.md`](README.md).

### 1. Unconjugated Transpose in Corollary 3 (`coro:gramians`, `manuscript.tex:333-355`, `arXiv:2504.14721v1`)

- **Source statement**: Corollary 3 (`manuscript.tex:335-345`) assumes that the Fourier diagonal
  blocks of $\mathscr{A}, \mathscr{B}, \mathscr{C}$ lie in $\mathbb{R}^{n \times n}$
  (`manuscript.tex:333`) and writes the decoupled controllability Lyapunov equations as
  $\mathbf{W}^{\mathrm{c}}_j - \mathbf{A}_j \mathbf{W}^{\mathrm{c}}_j \mathbf{A}_j^{\top} =
  \mathbf{B}_j \mathbf{B}_j^{\top}$ for $j = 1, \dots, s$ (`manuscript.tex:342`, with the
  unconjugated transpose $\mathcal{F}\{\xi(\mathscr{A})\}^{\top}$ also appearing in the proof at
  `manuscript.tex:351`).
- **Mathematical discrepancy**: Even when $\mathscr{A}, \mathscr{B}, \mathscr{C}$ are real
  third-order tensors, for $s \ge 3$ their discrete Fourier transform blocks
  $\mathbf{A}_j, \mathbf{B}_j, \mathbf{W}^{\mathrm{c}}_j \in \mathbb{C}^{n \times n}$ are
  generally non-real complex matrices, and the DFT transforms T-transposition
  $\mathscr{X}^{\top}$ into the Hermitian conjugate transpose $\mathbf{X}_j^*$ rather than the
  unconjugated transpose $\mathbf{X}_j^{\top}$. The unconjugated transpose equation holds in
  general only when the third-mode tubes are even under negation modulo $s$ (`IsMode3Even`, i.e.,
  $\mathscr{X}_{::d} = \mathscr{X}_{::(-d)}$ for all $d$).
- **Counterexample theorem (`GramiansAndLyapunov.lean`)**:
  `Papers.arxiv_2504_14721.exists_real_tpds_ctrlGramian_not_unconjugated_fourier_lyapunov`
  exhibits an explicit real TPDS with $n = m = l = 1$, $s = 3$ that has summable controllability
  Gramian (`HasSummableCtrlGramian`), is controllable (`IsTPDSControllable`), satisfies the exact
  Hermitian Fourier Lyapunov equations (`SatisfiesCtrlTLyapunov`), and has non-real complex Fourier
  blocks while failing the unconjugated transpose equation at frequency block $k = 1$.
- **Sharp repair (`GramiansAndLyapunov.lean`)**:
  `Papers.arxiv_2504_14721.satisfiesCtrlTLyapunov_iff_realFourierBlock` and
  `Papers.arxiv_2504_14721.satisfiesObsTLyapunov_iff_realFourierBlock` establish the exact
  decoupling into Hermitian conjugate-transpose matrix Lyapunov equations unconditionally for all
  real TPDSs; `Papers.arxiv_2504_14721.satisfiesCtrlTLyapunov_iff_realFourierBlock_transposeLyapunov_of_isMode3Even`
  and `Papers.arxiv_2504_14721.satisfiesObsTLyapunov_iff_realFourierBlock_transposeLyapunov_of_isMode3Even`
  recover the unconjugated transpose equations under `IsMode3Even`.

### 2. Truncated T-BT Controllability and Observability Preservation (`manuscript.tex:384`, `arXiv:2504.14721v1`)

- **Source statement**: Section III-A (`manuscript.tex:384`) states unconditionally that "T-BT
  preserves controllability and observability, ensuring that the reduced system maintains both
  properties."
- **Mathematical discrepancy**: For full-order balancing ($r = n$), controllability and
  observability are preserved unconditionally (`SimilarityBalancing.lean`). When truncating to
  strictly lower state dimension $r < n$, however, equal retained and truncated Hankel singular
  values can cause truncated T-BT to lose controllability or observability (the discrete-time
  Pernebo–Silverman condition requires strict separation between retained and truncated Hankel
  singular values).
- **Counterexample theorems (`TruncatedPreservation.lean`)**:
  `Papers.arxiv_2504_14721.exists_tbtReduce_trunc_not_controllable_of_equal_hsv` and
  `Papers.arxiv_2504_14721.exists_tbtReduce_trunc_not_observable_of_equal_hsv` exhibit
  Schur-stable, controllable, and observable real TPDSs ($n = 2, r = k = m = l = s = 1$) with
  coinciding Hankel singular values $\sigma_0 = \sigma_1 = 1$ whose $1$-state T-BT truncations fail
  controllability and observability, respectively.
- **Sharp repair (`SimilarityBalancing.lean`, `TruncatedPreservation.lean`)**:
  `Papers.arxiv_2504_14721.isTPDSControllable_tbtReduce_full` and
  `Papers.arxiv_2504_14721.isTPDSObservable_tbtReduce_full` prove unconditional preservation at
  full order, and `Papers.arxiv_2504_14721.isTPDSControllable_tbtReduce_trunc_of_gap` and
  `Papers.arxiv_2504_14721.isTPDSObservable_tbtReduce_trunc_of_gap` establish the sharp
  Pernebo–Silverman preservation theorem for truncated T-BT under strict frequency-wise singular
  value separation $\sigma_{r+j}^{(i)} < \sigma_l^{(i)}$.

### 3. Omitted T-Transpose in Full Balancing Inverse (`manuscript.tex:445`, `arXiv:2504.14721v1`)

- **Source statement**: In the proof of Proposition 4 (`manuscript.tex:445`), given the full-order
  T-SVD $\mathscr{H} = \tilde{\mathscr{U}} \circledast \tilde{\mathscr{S}} \circledast
  \tilde{\mathscr{V}}^{\top}$ of $\mathscr{H} = \mathscr{Z}_{\mathrm{o}}^{\top} \circledast
  \mathscr{Z}_{\mathrm{c}}$ and the balancing transformation $\mathscr{T} = \mathscr{Z}_{\mathrm{c}}
  \circledast \tilde{\mathscr{V}} \circledast \tilde{\mathscr{S}}^{-1/2}$, the text writes
  $\mathscr{T}^{-1} = \mathscr{Z}_{\mathrm{o}} \circledast \tilde{\mathscr{U}} \circledast
  \tilde{\mathscr{S}}^{-1/2}$ without the outer T-transpose.
- **Mathematical discrepancy**: Because
  $\tilde{\mathscr{U}}^{\top} \circledast \mathscr{Z}_{\mathrm{o}}^{\top} \circledast
  \mathscr{Z}_{\mathrm{c}} \circledast \tilde{\mathscr{V}} = \tilde{\mathscr{S}}$, the two-sided
  T-inverse of $\mathscr{T} = \mathscr{P}$ is $\mathscr{Q}^{\top} = (\mathscr{Z}_{\mathrm{o}}
  \circledast \tilde{\mathscr{U}} \circledast \tilde{\mathscr{S}}^{-1/2})^{\top} =
  \tilde{\mathscr{S}}^{-1/2} \circledast \tilde{\mathscr{U}}^{\top} \circledast
  \mathscr{Z}_{\mathrm{o}}^{\top}$, whereas the untransposed tensor
  $\mathscr{Q} = \mathscr{Z}_{\mathrm{o}} \circledast \tilde{\mathscr{U}} \circledast
  \tilde{\mathscr{S}}^{-1/2}$ is neither a left nor a right T-inverse of $\mathscr{T}$ in general.
- **Counterexample theorem (`BalancedTruncation.lean`)**:
  `Papers.arxiv_2504_14721.exists_full_balance_inv_formula_missing_transpose_false` constructs a
  Schur-stable, controllable, and observable real TPDS ($n = m = l = 2$, $s = 1$) with Gramian
  factors $\mathscr{Z}_{\mathrm{c}}, \mathscr{Z}_{\mathrm{o}}$ and complete T-SVD
  $(\tilde{\mathscr{U}}, \tilde{\mathscr{S}}, \tilde{\mathscr{V}})$ such that
  `IsTInverse (tbtTransformP Zc V S) (tTranspose (tbtTransformQ Zo U S))` holds, while both
  `tProd (tbtTransformQ Zo U S) (tbtTransformP Zc V S) ≠ tId 2 1` and
  `tProd (tbtTransformP Zc V S) (tbtTransformQ Zo U S) ≠ tId 2 1`.
- **Sharp repair (`SimilarityBalancing.lean`, `BalancedTruncation.lean`)**:
  `Papers.arxiv_2504_14721.isTInverse_tbtTransformP_tTranspose_tbtTransformQ` proves the
  two-sided inverse identity for `tTranspose (tbtTransformQ Zo U S)`, preserving full Proposition 4
  (`Papers.arxiv_2504_14721.tbt_hInfty_error_bound`).

### 4. Non-Real Schur-Complement Lyapunov Equations on $|z| = 1$ (`manuscript.tex:488-496`, `arXiv:2504.14721v1`)

- **Source statement**: In the proof of Proposition 4 (`manuscript.tex:492-496`), the
  frequency-dependent Schur-complement tensors $\hat{\mathscr{A}}(z) \in \mathbb{R}^{k \times k
  \times s}$, $\hat{\mathscr{B}}(z) \in \mathbb{R}^{k \times m \times s}$, and
  $\hat{\mathscr{C}}(z) \in \mathbb{R}^{l \times k \times s}$ on $|z| = 1$ are written as real
  tensors, and $\tilde{\mathscr{S}}_2$ is claimed to satisfy the T-Lyapunov equations associated
  with $\hat{\mathscr{A}}(z), \hat{\mathscr{B}}(z), \hat{\mathscr{C}}(z)$ (which in the paper's
  notation use the unconjugated T-transpose).
- **Mathematical discrepancy**: For unit-circle frequencies $z \in \mathbb{C}$ with $|z| = 1$ and
  $z \notin \mathbb{R}$ (such as $z = i$), the Schur-complement blocks $\hat{\mathbf{A}}_j(z)$,
  $\hat{\mathbf{B}}_j(z)$, $\hat{\mathbf{C}}_j(z)$ are genuinely complex matrices even when $s = 1$
  and the balanced TPDS is real. As established in discrete-time balanced truncation theory (Al-Saggaf
  and Franklin, 1987, Theorem 1), $\tilde{\mathbf{S}}_2$ satisfies the *Hermitian conjugate-transpose*
  Lyapunov positive-semidefinite inequalities
  $\tilde{\mathbf{S}}_2 - \hat{\mathbf{A}}_j(z) \tilde{\mathbf{S}}_2 \hat{\mathbf{A}}_j(z)^* -
  \hat{\mathbf{B}}_j(z) \hat{\mathbf{B}}_j(z)^* \succeq 0$ and
  $\tilde{\mathbf{S}}_2 - \hat{\mathbf{A}}_j(z)^* \tilde{\mathbf{S}}_2 \hat{\mathbf{A}}_j(z) -
  \hat{\mathbf{C}}_j(z)^* \hat{\mathbf{C}}_j(z) \succeq 0$, rather than unconjugated-transpose
  identities.
- **Counterexample theorem (`BalancedTruncation.lean`)**:
  `Papers.arxiv_2504_14721.exists_schur_complement_nonreal_and_not_unconjugated_lyapunov` exhibits
  a Schur-stable, controllable, observable, and already-balanced real TPDS ($n = m = l = 2$,
  $s = 1$, `ctrlGramian = obsGramian = tId 2 1`) such that at $z = i$, `schurAhat` has strictly
  nonzero imaginary part, the conjugate-transpose Schur Lyapunov PSD inequality holds, and the
  unconjugated-transpose expression is nonzero.
- **Sharp repair (`DiscreteBTBound.lean`, `BalancedTruncation.lean`)**:
  `Papers.arxiv_2504_14721.posSemidef_schur_lyapunov_ctrl` and
  `Papers.arxiv_2504_14721.posSemidef_schur_lyapunov_obs` establish the Hermitian
  conjugate-transpose Schur Lyapunov PSD inequalities on $|z| = 1$, yielding the unconditional
  Proposition 4 error bound (`Papers.arxiv_2504_14721.tbt_hInfty_error_bound_of_factors` and
  `Papers.arxiv_2504_14721.tbt_hInfty_error_bound`).
