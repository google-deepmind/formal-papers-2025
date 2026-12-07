# Residual-Based Chebyshev Filtered Subspace Iteration (`arXiv:2503.22652v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical theory, algorithms,
subspace-angle convergence theorems, and floating-point / approximate-inverse error analysis from
**arXiv:2503.22652v5**, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record statement discrepancies found during the Lean 4 formalization of
`main.tex` (`arXiv:2503.22652v5`, together with two earlier `v1` preprint typos resolved in `v5`),
along with their compiling Lean counterexamples on canonical `Matrix` / `EuclideanSpace` carriers
(`Papers/arxiv_2503_22652/Errata.lean`), their repaired formal statements under standard Lean
axioms, and concise formalization notes for minor Appendix proof-display adjustments.

---

### 1. Sign inversion in the ChFSI scaling recurrence (`arXiv:2503.22652v1`, Section 2.1; fixed in `v5`)

1. **Source location**: Section 2.1, ChFSI scaling recurrence (`arXiv:2503.22652v1`; resolved in
   `arXiv:2503.22652v5`).
2. **Note**: The earlier `v1` preprint printed
   $\sigma_{k+1} = 1 / (\sigma_k - 2/\sigma_1)$ alongside $\sigma_1 = e/(a_{\mathrm{low}} - c)$,
   whereas the Chebyshev three-term identity requires $\sigma_{k+1} = 1 / (2/\sigma_1 - \sigma_k)$
   (which `arXiv:2503.22652v5`, Algorithm 2, and Algorithm 3 all implement). With the negated
   `v1` denominator at $k = 1$, $\sigma_2$ changes sign relative to $T_1/T_2$ and the resulting
   degree-2 vector disagrees with $C_2(H) X$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2503_22652/Errata.lean`):
   `Papers.arxiv_2503_22652.errata_eqn_ChFSIrecurrence_sigma_counterexample` constructs
   `A = diag(0, 1, 3)`, `B = I`, `X = [3/5; 4/5; 0]`, `a_low = 0 = \lambda_1`,
   `\lambda_T = 1 = \lambda_2`, `\lambda_{\max} = 3 = \lambda_3` on `Fin 3` (`n = 1, k = 2`),
   where all standing spectral and subspace assumptions hold (`0 < \theta_0 < \pi/2`) and the
   `(0, 0)` entry of `printedChfsiIter (ghepOp B A) 0 1 3 X 2` evaluates to `-3/5`, whereas
   `(C_2(H) X)_{0,0} = 3/5`.
4. **Formalization** (`Papers/arxiv_2503_22652/Chebyshev.lean`, `ChFSI.lean`):
   `Papers.arxiv_2503_22652.chebSigma` defines $\sigma_{k+1} = 1 / (2/\sigma_1 - \sigma_k)$
   matching `arXiv:2503.22652v5`, `chebSigma_eq_T_div` proves
   $\sigma_k = T_{k-1}(\mathcal{L}(a_{\mathrm{low}})) / T_k(\mathcal{L}(a_{\mathrm{low}}))$, and
   `chfsiIter_eq_aeval` proves
   `chfsiIter H aLow lamT lamMax X k = aeval H (scaledChebPoly aLow lamT lamMax k) * X`.

---

### 2. Swapped register returned by Algorithm 2 (`arXiv:2503.22652v1`, Section 2.1; fixed in `v5`)

1. **Source location**: Section 2.1, Algorithm 2 (`arXiv:2503.22652v1`; resolved in
   `arXiv:2503.22652v5`).
2. **Note**: In `arXiv:2503.22652v1`, Algorithm 2 initialized `X ← X^{(i)}`,
   `Y ← (\sigma_1/e)(H - cI) X^{(i)}`, computed `Y_k` into `X`, executed `swap(X, Y)` at the end
   of every iteration `for k ← 2 to p`, and then executed `RETURN X`, returning `Y_{p-1}` instead
   of `Y_p = C_p(H) X^{(i)}`. In `arXiv:2503.22652v5`, Algorithm 2 returns `Y`.
3. **Compiling Lean counterexample** (`Papers/arxiv_2503_22652/Errata.lean`):
   `Papers.arxiv_2503_22652.errata_alg_chebFilt_return_counterexample` models the `v1` return of
   `X` literally as `printedAlgChebFilt` and proves on `Fin 3` (`A = diag(0, 1, 3)`, `B = I`,
   `X = [3/5; 4/5; 0]`, `a_low = 0 = \lambda_1`, `\lambda_T = 1 = \lambda_2`,
   `\lambda_{\max} = 3 = \lambda_3`) that `printedAlgChebFilt` differs from `C_p(H) X` in row `1`
   at both `p = 1` (`4/5 ≠ 2/5`) and `p = 2` (`2/5 ≠ 4/35`).
4. **Formalization** (`Papers/arxiv_2503_22652/ChFSI.lean`):
   `Papers.arxiv_2503_22652.chebFiltRegisters` tracks the two-register state and
   `chebFiltRegisters_eq` proves that after `t` loop iterations the second register
   `(chebFiltRegisters ...).2.1` equals `chfsiIter H aLow lamT lamMax X (t + 1)`, so returning `Y`
   (as in `arXiv:2503.22652v5`) yields `Y_p = C_p(H) X` for all `p \ge 1`. (Algorithm 3 similarly
   reconstructs the output from `\bR_{\bY}` and `\bLam_{\bY}` after the swap and agrees with `Y_p`,
   as verified in `rChFSiGhepOutput_eq`.)

---

### 3. Omitted $B^{\pm 1/2}$ metric distortion factors in Lemma A.4 (`arXiv:2503.22652v5`, Appendix A)

1. **Source location**: `main.tex` (`arXiv:2503.22652v5`), Appendix A,
   Lemma A.4 (two-norm residual bound, writing $\Lambda^{(i)} = {X^{(i)}}^\dagger H X^{(i)}$ and
   $\|R^{(i)}\| \le 2 \|H\| \sin \angle(\mathcal{S}^{(i)}, \mathcal{S})$).
2. **Note**: For a general positive definite metric matrix $B \ne I$, the trial
   basis satisfies ${X^{(i)}}^\dagger B X^{(i)} = I$, while $\hat{X}^{(i)} = B^{1/2} X^{(i)}$ is
   Euclidean-orthonormal and satisfies $\hat{H} \hat{X}^{(i)} - \hat{X}^{(i)} \Lambda^{(i)} =
   B^{1/2} R^{(i)}$ with $\Lambda^{(i)} = {X^{(i)}}^\dagger A X^{(i)} = {\hat{X}^{(i)\dagger}}
   \hat{H} \hat{X}^{(i)}$. Consequently, the standard-inner-product argument gives
   $\|B^{1/2} R^{(i)}\| \le 2 \|\hat{H}\| \sin \angle(\mathcal{S}^{(i)}, \mathcal{S})$ and
   $\|R^{(i)}\| \le 2 \|B^{-1/2}\| \|\hat{H}\| \sin \angle(\mathcal{S}^{(i)}, \mathcal{S})$, whereas
   omitting $B^{\pm 1/2}$ yields an inequality $\|R^{(i)}\| \le 2 \|H\| \sin \theta$ that does not
   hold in general when $B \ne I$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2503_22652/Errata.lean`):
   `Papers.arxiv_2503_22652.errata_lem_TwoNormBound_counterexample` constructs
   `A = diag(1/10000, 2, 4)`, `B = diag(1/10000, 1, 1)`, `X = [60; 4/5; 0]`, `Lam = Xᴴ A X` on
   `Fin 3`, verifying `A.IsHermitian`, `B.PosDef`, `Xᴴ B X = 1`, Rayleigh–Ritz optimality, and
   `\hat{H} = diag(1, 2, 4)`, while
   `‖ghepOp B A * X - X * Lam‖ ≥ 192/5 > 32/5 = 2 ‖ghepOp B A‖ sin ∠(S^{(i)}, S)`.
4. **Repaired formalization** (`Papers/arxiv_2503_22652/RChFSI.lean`):
   - `Papers.arxiv_2503_22652.twoNormBound_metric`:
     $\|B^{1/2} (H X - X \Lambda)\| \le 2 \|\hat{H}\| \sin \angle(\mathcal{S}^{(i)}, \mathcal{S})$.
   - `Papers.arxiv_2503_22652.twoNormBound`:
     $\|H X - X \Lambda\| \le 2 \|B^{-1/2}\| \|\hat{H}\| \sin \angle(\mathcal{S}^{(i)}, \mathcal{S})$.
   - `Papers.arxiv_2503_22652.twoNormBound_std`: exact specialization
     $\|H X - X \Lambda\| \le 2 \|H\| \sin \theta$ when $B = I$.

---

### 4. Converse logical direction and $B^{\pm 1/2}$ metric factors in Theorem 3.5 (`arXiv:2503.22652v5`, Section 3.2.2)

1. **Source location**: `main.tex` (`arXiv:2503.22652v5`), Section 3.2.2,
   Theorem 3.5 ($\abs{C_p(\lambda_n)} - \abs{C_p(\lambda_{n+1})} > 2 \norm{\bH} (\gamma_m \eta_p + \zeta \tilde{\eta}_p) (1 + \tan \angle(\mathcal{S}^{(i)}, \mathcal{S}))$).
2. **Note**:
   - **(a) Metric factors (and `v1` omitted $\zeta \tilde{\eta}_p$ term)**: In `arXiv:2503.22652v5`,
     Theorem 3.5 includes $\gamma_m \eta_p + \zeta \tilde{\eta}_p$; however, metric conversion from
     Theorem 3.4 to $\hat{\Delta}_p^{(i)} = B^{1/2} \Delta_p^{(i)}$ and Lemma A.4 still requires
     the condition-number / spectral-norm prefactor $2 \|B^{1/2}\| \|B^{-1/2}\| \|\hat{H}\|$ in
     place of $2 \|H\|$. (In the earlier `v1` preprint, Theorem 3.5 also omitted the
     $\zeta \tilde{\eta}_p$ term, so when $\gamma_m = 0$ and $D \ne B$ the `v1` inequality failed
     sufficiency, as recorded in `errata_thm_rChFSI_missing_zeta_counterexample`.)
   - **(b) Converse logical direction (failure of necessity in `v5`)**: Theorem 3.5 describes the
     inequality as a "necessary condition" for $\angle(\underline{\mathcal{S}}^{(i+1)}, \mathcal{S}) <
     \angle(\mathcal{S}^{(i)}, \mathcal{S})$, whereas its proof derives an upper bound sufficient
     for the approximate-convergence inequality to enforce contraction. With exact arithmetic
     (`B = D = I`, exact multiplication) and nominal bound $\gamma_m = 1$, the angle decreases
     strictly even when the RHS exceeds $|C_p(\lambda_n)| - |C_p(\lambda_{n+1})|$.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2503.22652/Errata.lean`):
   - `Papers.arxiv_2503_22652.errata_thm_rChFSI_missing_zeta_counterexample` (`Fin 3`,
     `A = diag(0, 1, 3)`, `B = I`, `D = diag(1, 1/100, 1)`, `X = [4/5; 3/5; 0]`,
     `a_low = 0 = \lambda_1`, `\lambda_T = 1 = \lambda_2`, `\lambda_{\max} = 3 = \lambda_3`,
     `p = 2`, `\gamma_m = 0`): the printed inequality holds (`6/7 > 0`) for every `\tilde{\eta}_2`,
     yet `\tan \theta` increases from `3/4` to `23134611/17500`.
   - `Papers.arxiv_2503_22652.errata_thm_rChFSI_not_necessary_counterexample` (`Fin 3`,
     `A = diag(0, 1, 3)`, `B = D = I`, `X = [4/5; 3/5; 0]`, exact `*`, `\gamma_m = 1`): `\tan \theta`
     decreases strictly from `3/4` to `3/28`, yet the printed inequality fails (`6/7 \le (21/2) \tilde{\eta}_2`)
     for every `\tilde{\eta}_2 \ge 1`.
4. **Repaired formalization** (`Papers/arxiv-2503.22652/RChFSIError.lean`, `RChFSITrajectory.lean`):
   - `Papers.arxiv_2503_22652.rChFSI_sufficient_decrease` proves strict angle decrease under the
     sufficient condition
     $2 \|B^{1/2}\| \|B^{-1/2}\| \|\hat{H}\| (\gamma_m \eta_p + \zeta \tilde{\eta}_p) (1 + \tan \theta) < |C_p(\lambda_n)| - |C_p(\lambda_{n+1})|$.
   - `Papers.arxiv_2503_22652.rChFSI_fixed_point_at_zero`, `rChFSI_step_unif_contraction`,
     `rChFSI_trajectory_persistence`, and `rChFSI_trajectory_residual_tendsto_zero` generalize this
     to all $\theta \in [0, \pi/2)$ and prove multi-step persistence and asymptotic residual
     vanishing across all Rayleigh–Ritz iterations (`\theta_i \to 0`).

---

### Formalization Notes on Appendix Proof Displays

While the theorem statements themselves remain sound as formal existential bounds in `thm:errGen`,
`thm:deltaNChFSI`, and `thm:dkboundGen`, the constructive constants $\eta_k, \tilde{\eta}_k$ in the
Appendix proofs required minor index and norm adjustments (reflected in our constructive definitions
and `norm_errRec_le`, `deltaNChFSI_mul_norm`, `deltaNChFSI`, `deltaNChFSI_ghep_unif`, and
`dkboundGen`):

- **Appendix A (`thm:errGen`, line 734)** (`ErrorRecurrence.lean`): line 734 omits $|a_k|$ on $h_0$,
  whereas the matrix $F_k$ (line 741) and final estimate (line 765) use $|a_k| h_0$;
  `errRecStepMat` uses $|a_k| \|H\| + |b_k| + |a_k| h_0$.
- **Appendix B (`prf:deltaNChFSI`, lines 804–810)** (`ChFSIError.lean`): subtracting $Y_1$ from
  $\underline{Y}_1$ yields $\Delta_1 = (\sigma_1/e)(D^{-1} - B^{-1}) A X$ (carrying $\|A\|$); two
  inexact multiplications yield $\gamma_m (2 + \gamma_m) \|D^{-1}\| \|A\| \|\underline{Y}_t\|$
  (involving $\|D^{-1}\|$ rather than $\|D\|^{-1}$ and retaining $\gamma_m^2$); `deltaNChFSI_mul_norm`
  retains $\|X\|$ for general $X$ (with `deltaNChFSI_ghep_unif` bounding $\|X\| \le \|B^{-1/2}\|$
  when $X^\dagger B X = I$); and step-dependent norms $\|C_{t+1}(H)\|$ remain inside the sum over $t$
  rather than factoring $\|C_k(H)\|$ outside $g_{k-1}^1$.
- **Appendix C (`prf:dkboundGen`, lines 819–829)** (`RChFSIError.lean`): two inexact multiplications
  yield $\gamma_m \|D^{-1}\| (1 + (1 + \gamma_m) \|D^{-1}\| \|D\|) \|A\| \|D^{-1} \underline{Z}_t\|$;
  since $D^{-1} Z_t = C_t(H) X - X C_t(\Lambda)$, `rkbound` bounds $\|D^{-1} Z_t\| \le f_t \|R\|$
  directly without the extra $\|D^{-1} B\|$ factor in line 823; and step-dependent $f_{t+1}$ and
  $\|\Lambda_{t+1}\|$ remain inside the sum over $t$ rather than factoring outside $g_{k-1}^1$.

## Source & Attribution

- **Title**: *Residual-based Chebyshev filtered subspace iteration for sparse Hermitian eigenvalue
  problems tolerant to inexact matrix-vector products with applications to Kohn-Sham density
  functional theory*
- **Author(s)**: Nikhil Kodali, Kartick Ramakrishnan, and Phani Motamarri
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2503.22652 (`arXiv:2503.22652v5`, submitted 2026-03-16,
  updated 2026-03-18; compiled LaTeX source `main.tex`, `arXiv physics.comp-ph` (2026))
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from `arXiv:2503.22652v5` (with
  explicit repairs and counterexamples for printed discrepancies documented in
  `## Formalization Notes`). No endorsement by or affiliation with the original authors is implied.

## Scope

- **Root umbrella module**: `Papers/arxiv-2503.22652.lean` (`Papers.arxiv_2503_22652`),
  declaring all mathematical definitions and theorems inside `namespace Papers.arxiv_2503_22652`
  under standard Lean axioms over canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix,
  polynomial, continuous functional calculus, principal-angle, and IEEE floating-point types.
- **Included mathematical content**: All mathematical definitions, recurrences, algorithms,
  auxiliary lemmas, and error/convergence theorems in **Sections 2–3** and **Appendices A–C** of
  `arXiv:2503.22652v5`, extended with multi-step Rayleigh–Ritz trajectory persistence, asymptotic
  eigenresidual and filtering-error vanishing, and a non-diagonal `Fin 3` joint intended-domain
  non-vacuity witness.
- **Empirically evaluated numerical benchmarks (outside theorem formalization)**: Section 4
  (`tab:problemSizes`, Figures 1–8) reports floating-point (FP64/FP32/TF32/TF32B) residual histories
  and GPU speedups on finite-element Kohn-Sham DFT matrices computed in DFT-FE on Aurora; those
  empirical measurements are outside mathematical theorem formalization.

## Mathematical Summary & Highlights

1. **Shifted/scaled Chebyshev polynomials & generalized Hermitian pencils (`Chebyshev.lean`)**:
   Defines `chebCenter`, `chebHalfWidth`, `chebAffineScalar`, `chebAffinePoly`, `scaledChebPoly`,
   `chebSigma`, and `chebRecCoeff{A,B,C}`; proves `chebSigma_eq_T_div`,
   `scaledChebPoly_succ_succ`, minimax boundedness on `[\lambda_T, \lambda_{\max}]`, strict
   monotonicity on `(-\infty, \lambda_T]`, similarity reduction
   $B^{1/2} C_k(H) = C_k(\hat{H}) B^{1/2}$ (`sqrt_mul_aeval_ghepOp`), and ordered eigendecomposition
   (`exists_ordered_ghep_eigendecomp`).
2. **Principal angles & Zhu–Knyazev block tangent formula (`SubspaceAngle.lean`)**:
   Establishes unitary invariance (`maxPrincipalAngle_map_unitary`), the orthonormal-basis sine
   formula (`sin_maxPrincipalAngle_range_eq_l2OpNorm_conjTranspose_mul`), and the full
   block-coordinate tangent and secant characterizations
   (`disjoint_range_blockBotId_iff_isUnit`, `rank_top_eq_iff_isUnit`,
   `tan_maxPrincipalAngle_range_blockTopId`, `l2_opNorm_inv_topBlock_eq_inv_cos`).
3. **Floating-point matmul & error recurrences (`ErrorRecurrence.lean`)**:
   Proves Higham's spectral-norm bounds for `FloatingPoint.flMatMul` (`fpErrorMatmul_real`) and
   `FloatingPoint.flGaussMatMul` (`fpErrorMatmul_complex`), Banach perturbation stability
   (`l2_opNorm_le_two_mul_of_norm_inv_sub_le`), and the 2-step companion-matrix bound
   `norm_errRec_le` / `norm_errRec_le_const` (`errRecG0`, `errRecG1`).
4. **ChFSI algorithms & single-step principal-angle convergence (`ChFSI.lean`, `ChFSIError.lean`)**:
   Proves `chfsiIter_eq_aeval`, the corrected Algorithm 2 two-register invariant
   `chebFiltRegisters_eq`, Rayleigh–Ritz $B$-orthonormalization `exists_rayleighRitz_update`, exact
   ChFSI convergence (`accurateConv`, `accurateConv_ghep`), perturbed ChFSI convergence
   (`apprxConv_unfactored`, `apprxConv`, `apprxConv_strict_decrease`,
   `apprxConv_strict_decrease_iff`, `apprxConv_two_sqrt_two_bound`), and explicit/uniform inexact
   ChFSI error bounds (`deltaNChFSI_mul_norm`, `deltaNChFSI`, `deltaNChFSI_le_unif`,
   `deltaNChFSI_ghep_unif`, `deltaNChFSI_flMatMul_unif`, `deltaNChFSI_flGaussMatMul_unif`).
5. **R-ChFSI recurrence, metric-corrected residual bounds & multi-step trajectories
   (`RChFSI.lean`, `RChFSIError.lean`, `RChFSITrajectory.lean`)**:
   Formalizes the exact and mixed-precision R-ChFSI recurrences (`rChFSIZIter_eq_weightedResidual`,
   Algorithm 3 invariant `rChFSiGhepOutput_eq`), polynomial commutator bound `rkbound`,
   metric-corrected residual bounds `twoNormBound_metric` and `twoNormBound`
   ($\|R\| \le 2 \|B^{-1/2}\| \|\hat{H}\| \sin \theta$), inexact R-ChFSI error bounds `dkboundGen`
   and `dkboundGen_le_unif`, repaired sufficient-decrease theorem `rChFSI_sufficient_decrease`,
   the $\theta = 0$ fixed-point boundary `rChFSI_fixed_point_at_zero`, multi-step trajectory
   persistence `rChFSI_trajectory_persistence`, asymptotic eigenresidual and filtering-error decay
   `rChFSI_trajectory_residual_tendsto_zero`, infinite trajectory existence
   `exists_rChFSI_trajectory`, and the concrete non-diagonal `Fin 3` witness
   `rChFSI_joint_nonvacuity_witness`.
6. **Printed statement discrepancies (`Errata.lean`, `## Formalization Notes`)**:
   Provides explicit finite-dimensional counterexamples on `Fin 3` `Matrix` / `EuclideanSpace`
   carriers satisfying all standing spectral and subspace assumptions for the `v5` defects
   (omitted $B^{\pm 1/2}$ metric factors in Lemma A.4 and the converse necessity direction in
   Theorem 3.5), as well as the earlier `v1` preprint typos (the sign inversion in the ChFSI
   scaling recurrence, the swapped return register in Algorithm 2, and the omitted
   $\zeta \tilde{\eta}_p$ term in Theorem 3.5).

## Source-to-Module Mapping

| Source Location (`main.tex`, `arXiv:2503.22652v5`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (Generalized eigenproblem, Sec. 2.1, ChFSI scaling recurrence) | `Chebyshev.lean`, `Errata.lean` | `scaledChebPoly`, `chebSigma`, `chebSigma_eq_T_div`, `ghepOp`, `transformedHermitian`, `sqrt_mul_aeval_ghepOp`, `exists_ordered_ghep_eigendecomp`, `errata_eqn_ChFSIrecurrence_sigma_counterexample` |
| Sec. 2.1 (Algorithm 1, Algorithm 2) | `ChFSI.lean`, `Errata.lean` | `chfsiIter`, `chfsiIter_eq_aeval`, `chebFiltRegisters_eq`, `exists_rayleighRitz_update`, `errata_alg_chebFilt_return_counterexample` |
| Sec. 2.1.1 (Definition 2.1, Theorem 2.2) & App. A (Block tangent lemma) | `SubspaceAngle.lean`, `ChFSI.lean` | `maxPrincipalAngle_map_unitary`, `sin_maxPrincipalAngle_range_eq_l2OpNorm_conjTranspose_mul`, `tan_maxPrincipalAngle_range_blockTopId`, `l2_opNorm_inv_topBlock_eq_inv_cos`, `accurateConv`, `accurateConv_ghep` |
| Sec. 3.1 (Theorem 3.1) | `ChFSI.lean` | `apprxConv_unfactored`, `apprxConv`, `apprxConv_strict_decrease`, `apprxConv_strict_decrease_iff`, `apprxConv_two_sqrt_two_bound` |
| Sec. 3.2.1 (Theorem 3.2) & App. B (Proof of Theorem 3.2) | `ChFSIError.lean` | `inexactChFSIIter`, `chfsiErrEta`, `chfsiErrEtaTilde`, `deltaNChFSI_mul_norm`, `deltaNChFSI`, `deltaNChFSI_le_unif`, `deltaNChFSI_ghep_unif`, `deltaNChFSI_flMatMul_unif`, `deltaNChFSI_flGaussMatMul_unif` |
| App. A (Lemma A.1, Lemma A.2) | `ErrorRecurrence.lean` | `fpErrorMatmul_of_entryAbs_bound`, `fpErrorMatmul_real`, `fpErrorMatmul_complex`, `l2_opNorm_le_two_mul_of_norm_inv_sub_le`, `errRecStepMat`, `errRecG0`, `errRecG1`, `norm_errRec_le_const` |
| App. A (Lemma A.3, Lemma A.4) | `RChFSI.lean`, `Errata.lean` | `rChFSIPolyBound`, `rkbound`, `twoNormBound_metric`, `twoNormBound`, `twoNormBound_std`, `errata_lem_TwoNormBound_counterexample` |
| Sec. 3.2.2 (Proposition 3.3, Theorem 3.4, Algorithm 3) & App. C (Proof of Theorem 3.4) | `RChFSI.lean`, `RChFSIError.lean` | `weightedResidual`, `rChFSILamIter_eq_aeval`, `rChFSIZIter_eq_weightedResidual`, `inexactRChFSIIter`, `rChFSiGhepRegisters_eq`, `rChFSiGhepOutput_eq`, `dkboundGen`, `dkboundGen_le_unif`, `dkboundGen_flMatMul_unif`, `dkboundGen_flGaussMatMul_unif` |
| Sec. 3.2.2 (Theorem 3.5 & multi-step persistence) | `RChFSIError.lean`, `RChFSITrajectory.lean`, `Errata.lean` | `rChFSI_sufficient_decrease`, `rChFSI_fixed_point_at_zero`, `rChFSITrajectoryStep`, `rChFSIUnifErrorCoeff`, `rChFSI_step_unif_contraction`, `rChFSI_trajectory_persistence`, `rChFSI_trajectory_residual_tendsto_zero`, `exists_rChFSI_trajectory`, `rChFSI_joint_nonvacuity_witness`, `errata_thm_rChFSI_missing_zeta_counterexample`, `errata_thm_rChFSI_not_necessary_counterexample` |
