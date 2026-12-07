# Lean 4 Formalization of `arXiv:2507.10144`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nian Shao, *"A structural bound for cluster robustness of
randomized small-block Lanczos"* (`arXiv:2507.10144v2`, `math.NA`), in namespace
`Papers.arxiv_2507_10144` and exported by the umbrella module `Papers/arxiv_2507_10144.lean`.

## Source & Attribution

- **Title**: *A structural bound for cluster robustness of randomized small-block Lanczos*
- **Author(s)**: Nian Shao
- **Copyright**: Copyright © 2026 Nian Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10144 (`arXiv:2507.10144v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `ClusterRobustnessChiConjectureAt`, `ClusterRobustnessChiConjecture` (Section 3.2, Conjecture 1, `ConjectureAndApplications.lean`).

## Formalization Notes

This section records minor statement discrepancies and index/exponent misprints encountered during
the line-by-line formalization of `arXiv_new.tex` (Nian Shao, *"A structural bound for cluster
robustness of randomized small-block Lanczos"*, `arXiv:2507.10144v2`, licensed under CC BY 4.0),
together with both the kernel-verified counterexample/witness theorems and the amended theorems
proved in `Papers.arxiv_2507_10144` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All main results of the paper are formalized with zero omitted downstream results.

---

### 1. Definition 3 (`arXiv_new.tex:334-341`, line `338`): Index Quantifier `1 ≤ i ≠ j ≤ d`

- **Source text (`arXiv_new.tex:338, 340`)**:
  Defines fundamental matrix polynomials by requiring
  `F_i(B_j) = \delta_{ij} I` for `1 \le i \ne j \le d` (omitting `i = j`, where `F_i(B_i) = I` is
  needed; line `340` also prints `\{F_1, \dots, F_k\}` in place of `F_d`).
- **Witness under literal restriction**:
  `Papers.arxiv_2507_10144.exists_nonUnique_fundamentalPoly_i_ne_j` (`BlockVandermonde.lean`)
  constructs an invertible `4 × 4` block Vandermonde system (`d = 2, b = 2`) with two distinct
  families `F₁, F₂` (`F₁ i ≠ F₂ i` for every `i : Fin 2`) both satisfying `F_i(B_j) = \delta_{ij} I`
  for all `i \ne j`, showing that omitting `i = j` fails uniqueness in Proposition 1
  (`arXiv_new.tex:346-352`).
- **Amended formalization**:
  `Papers.arxiv_2507_10144.IsFundamentalPoly` requires `leftEval F (B j) = \delta_{ij} I` across
  all `j : Fin d`, under which `Papers.arxiv_2507_10144.existsUnique_isFundamentalPoly_of_isUnit`
  proves Proposition 1 in full.

---

### 2. Lemma 3 (`arXiv_new.tex:397-414, 517-555`) & Theorem 1 (`arXiv_new.tex:608-633`): Product Order

- **Source text (`arXiv_new.tex:231, 397-414, 517-555, 608-633`)**:
  Line `231` sets the non-commuting product convention `\prod_{i=1}^d A_i = A_1 A_2 \dotsb A_d`,
  yet Eq. (5) and Eq. (11) print the ascending product
  `(\lambda I - \widehat{B}_2) \dotsb (\lambda I - \widehat{B}_d) S_{1,d}^{-1}` with the forward
  inner recurrence `j = i + 1, \dots, d` for `S_{i,d}`. In contrast, the downward induction in
  lines `517–555` (Eq. (6), Eq. (8)) peels left linear factors from
  `j = d` down to `j = 2`, yielding the descending product
  `(\lambda I - \widehat{B}_d)(\lambda I - \widehat{B}_{d-1}) \dotsb (\lambda I - \widehat{B}_2) S_{1,d}^{-1}`
  and the corresponding backward inner recurrence `j = d, d - 1, \dots, i + 1` for `S_{i,d}`
  (agreeing with the printed forward order for `d \le 2` and differing for `d \ge 3` with
  non-commuting solvents).
- **Counterexample**:
  `Papers.arxiv_2507_10144.exists_litChainPolyZero_ne_fundamentalPoly_zero` (`ChainOfSolvents.lean`)
  exhibits a concrete `d = 3, b = 2` system where both `IsLitChainWellPosed` (all literal forward
  chain factors `S_{i,d}` and `\Omega_i` invertible) and `IsUnit (blockVandermonde B)` hold, yet
  the literal forward recurrence and ascending product `litChainPolyZero` fails
  `IsFundamentalPoly B 0` and differs from `fundamentalPoly B 0` at `0`.
- **Amended formalization**:
  `chainInner` and `chainProdAux` implement the true backward inner recurrence and descending
  product order under `Papers.arxiv_2507_10144.IsChainWellPosed` and
  `Papers.arxiv_2507_10144.IsAllCycleChainWellPosed` (`ChainOfSolvents.lean`), and
  `Papers.arxiv_2507_10144.scalarEval_fundamentalPoly_zero_eq_prod` and
  `Papers.arxiv_2507_10144.scalarEval_fundamentalPoly_eq_prod` prove Lemma 3 and Theorem 1.

---

### 3. Proof of Theorem 3 (`arXiv_new.tex:790`): Inverted Argument `\delta / 2` in Gaussian Norm Tail

- **Source text (`arXiv_new.tex:790`)**:
  Cites `[Rudelson2010]` as `\Pr(\|\Omega_0\| \le 2\sqrt{b} + \sqrt{2\log(\delta/2)}) \ge 1 - \delta`.
  For any `\delta \in (0, 2)`, `\log(\delta/2) < 0` (so `Real.sqrt (2 * Real.log (\delta / 2)) = 0`
  in Lean and `\sqrt{2\log(\delta/2)}` is undefined over `\mathbb{R}`).
- **Counterexample**:
  `Papers.arxiv_2507_10144.erratum_upper_tail_log_div_two` (`ErrataGaussianWishartPrelims.lean`)
  proves at `b = 1` and `\delta = 1 / 1000` that
  `(stdGaussianMatrix 1 1).real {G | ‖G‖ \le 2\sqrt{1} + \sqrt{2\log((1/1000)/2)}} < 1 - 1/1000`.
- **Amended formalization**:
  `Papers.arxiv_2507_10144.measureReal_l2OpNorm_gt_stdGaussianMatrix_le` (`GaussianMatrixTails.lean`)
  proves `(stdGaussianMatrix b b).real {G | 2 * √b + √(2 * log (2 / δ)) < ‖G‖} ≤ δ` for all
  `b : ℕ` and `0 < δ`.

---

### 4. Theorem 3 (`arXiv_new.tex:783`): Missing Fourth Power on `(2\sqrt{b} + \sqrt{2\log(2(m-d)/\delta)})^4`

- **Source text (`arXiv_new.tex:783`)**:
  States `c_\Omega^2 \le \frac{(dn - bd^2)^3}{\delta^4} (2\sqrt{b} + \sqrt{2\log(2(m-d)/\delta)})`
  with probability at least `1 - 4\delta`. Because `c_\Omega` contains two factors of
  `\max_{d+1 \le j \le m} \|\Omega_j\|` (`arXiv_new.tex:771-772`), `c_\Omega^2` scales quartically
  (`M^4`) rather than linearly (`M^1`) in `M = 2\sqrt{b} + \sqrt{2\log(2(m-d)/\delta)}` (and
  requires `1 \le d < m` so both `1 \le i \le d` and `d + 1 \le j \le m` are nonempty).
- **Counterexample**:
  `Papers.arxiv_2507_10144.erratum_cOmega_sq_missing_fourth_power`
  (`ErrataGaussianCounterexamples.lean`) proves at `b = 2 ^ 40, d = 1, m = 2, n = 2 * 2 ^ 40,
  U = 1, \delta = 1 / 5` that the unpowered bound fails with probability strictly greater than
  `4\delta = 4/5` (good-event probability strictly below `1 - 4\delta = 1/5`).
- **Amended formalization**:
  `Papers.arxiv_2507_10144.measureReal_blockConditionFactor_sq_gt_le` (`GaussianMatrixTails.lean`)
  and `Papers.arxiv_2507_10144.thm_sb_tail_bound` (`MainTheorem.lean`) prove the `1 - 4\delta`
  bound with the fourth power `(2 * √b + √(2 * log (2 * (m - d) / δ))) ^ 4` for all
  `1 ≤ b`, `1 ≤ d < m`, `m * b = n`, and `0 < δ`.

---

### 5. Section 3.1 Rank-Intersection Display (`arXiv_new.tex:888-891`)

- **Source text (`arXiv_new.tex:888-891`)**:
  Writes `\dim(\mathrm{range}(\widetilde{Q}) \cap \mathcal{K}_\ell(A, \Omega)) = \dim\mathrm{range}(\widetilde{Q}\widetilde{Q}^\Ttran [\Omega, A\Omega, \dots, A^{\ell-1}\Omega]) = \dim\mathrm{range}(\widetilde{Q}\widetilde{Q}^\Ttran \Omega) \le b`;
  equality requires projections onto complementary eigenspaces not to couple, whereas the upper
  bound `\le \dim\mathrm{range}(\widetilde{Q}\widetilde{Q}^\Ttran \Omega) \le b` always holds and
  suffices for the conclusion on line `892`.
- **Counterexample & repaired formalization**:
  `Papers.arxiv_2507_10144.exists_finrank_inf_lt_finrank_proj_fin_two` and
  `Papers.arxiv_2507_10144.exists_finrank_inf_lt_finrank_proj_fin_three`
  (`BlockTwoVandermonde.lean`) exhibit concrete symmetric matrices where strict inequality
  `\dim(\mathrm{range}(\widetilde{Q}) \cap \mathcal{K}_\ell(A, \Omega)) < \dim\mathrm{range}(\widetilde{Q}\widetilde{Q}^\Ttran \Omega)`
  occurs, while `Papers.arxiv_2507_10144.finrank_inf_blockKrylovSubspace_le` and
  `Papers.arxiv_2507_10144.not_range_le_blockKrylovSubspace_of_lt` prove the sharp upper bound
  `\le b` and impossibility of full eigenspace containment when multiplicity exceeds `b`.

---

### 6. Section 3.2.2 Two-Block Illustration (`arXiv_new.tex:1085, 1089`)

- **Source text (`arXiv_new.tex:1085, 1089`)**:
  Line `1085` prints `A = \mathrm{diag}\{A_{2b}, 3b I_b, 4b I_b, \dots, m I_b\} \in \mathbb{R}^{n \times n}`
  (writing `m I_b` in place of `m b I_b`), whereas lines `1091` (`B_k = k b I_b` for `3 \le k \le m`)
  and `1102` (`m b I_b`) use the intended `m`-block matrix
  `A = \mathrm{diag}\{A_{2b}, 3b I_b, \dots, m b I_b\} \in \mathbb{R}^{n \times n}` with `m b = n`
  (and when `m = 3`, only the single exterior block `3b I_b` is present). In addition, line `1089`
  prints `D_\perp \cdot \mathsf{Van}_\perp \cdot \mathsf{Van}^{-1} \cdot D^{-1}` without norm
  bars (compare Eq. (17) at line `801` and line `1105`).
- **Amended formalization**:
  `Papers.arxiv_2507_10144.sec3_twoBlock_van_perp_diag` and
  `Papers.arxiv_2507_10144.sec3_twoBlock_tan_equiv` (`TwoBlockEquivalence.lean`) formalize the
  `d = 2`, `m b = n` (`m \ge 3`) diagnostic family, proving the deterministic identity for
  `\mathsf{Van}_\perp` (holding almost surely for Gaussian `\Omega`) and establishing the
  two-sided equivalence between `\tan\angle(\mathrm{range}(Q), \mathcal{K}_2(A, \Omega))` and
  `\|\mathsf{Van}^{-1}\|` in terms of `D`, `D_\perp`, and `\mathrm{cond}(\Omega_0)` (with
  absolute constant `\sqrt{30}` for `m \ge 4`), which combines with `GaussianMatrixTails` to yield
  the high-probability equivalence.

## Paper-to-Lean Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2507_10144`.

| Paper Item (`arXiv_new.tex`) | Description | Lean Module | Primary Lean Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1, Eq. (2) (`L120-123, 190-195`) | Block Krylov matrix, block Krylov subspace `\mathcal{K}_\ell(A,\Omega)`, and Zhu–Knyazev principal-angle tangent identity | `BlockKrylov.lean` | `blockKrylovMatrix`, `blockKrylovSubspace`, `tan_maxPrincipalAngle_range_fromCols_inv` |
| Sec. 2, Def. 1 (Eq. (3), `L240-247`) | Right-coefficient matrix polynomials `\Phi(X)` and scalar lambda-matrix evaluations `\Phi(\lambda I)` | `MatrixPolyEval.lean` | `leftEval`, `scalarEval`, `scalarEval_eq_eval` |
| Sec. 2.1, Lemma 1 (`L256-285`) | Spectral-norm bound `\|\Phi(B)\| \le \sqrt{b}\|\Omega^{-1}\|\|\Omega\|\max_{\lambda}\|\Phi(\lambda I)\|` | `MatrixPolyEval.lean` | `norm_leftEval_le_sup'`, `norm_leftEval_le_sSup_Icc`, `norm_leftEval_le_sSup_of_monotone` |
| Sec. 2.2, Def. 2 (`L289-297`) | Left solvents, latent roots, left latent vectors, and generalized Bézout quotient factorization | `MatrixPolyEval.lean` | `IsLeftSolvent`, `IsLatentRoot`, `IsLeftLatentVector`, `leftSolventQuotient`, `exists_factor_sub_left_solvent` |
| Sec. 2.2, Lemma 2 (`L300-315`) | Characterization of left solvents via vanishing on all left eigenpairs | `MatrixPolyEval.lean` | `isLeftSolvent_iff_forall_leftEigenpair` |
| Sec. 2.3, Def. 3 (`L322-341`) | Block Vandermonde matrix `\mathsf{Van}` and fundamental matrix polynomials `F_1, \dots, F_d` | `BlockVandermonde.lean` | `blockVandermonde`, `blockVandermondeRect`, `IsFundamentalPoly`, `fundamentalPoly`, `exists_nonUnique_fundamentalPoly_i_ne_j` |
| Sec. 2.3, Proposition 1 (`L346-352`) | Existence, uniqueness, and Lagrange-type lambda-matrix interpolation expansion | `BlockVandermonde.lean` | `existsUnique_isFundamentalPoly_of_isUnit`, `scalarEval_eq_sum_fundamentalPoly` |
| Sec. 2.3, Example (`L354-358`) | `2 × 2` disjoint-spectrum matrices `B_1, B_2` with singular block Vandermonde matrix | `BlockTwoVandermonde.lean`, `BlockVandermonde.lean` | `exB1`, `exB2`, `exB1_exB2_disjoint_complex_spectrum`, `not_isUnit_blockVandermonde_exB1_exB2` |
| Sec. 2.3, Proposition 2 (`L360-390`) | Generic nonsingularity of `\mathsf{Van}` in Lebesgue measure and almost surely for Gaussian `[\Omega_1,\dots,\Omega_d]` | `BlockVandermonde.lean`, `GaussianMatrixTails.lean` | `volume_not_isUnit_blockVandermonde_eq_zero`, `ae_isUnit_blockVandermonde_volume`, `ae_isUnit_blockVandermonde_pi_stdGaussianMatrix` |
| Sec. 2.4, Lemma 3 (`L397-555`) | Chain-of-solvents recurrence `(S_{i,j}, \widehat{\Omega}_i, \widehat{B}_i)` and linear-factor product formula Eq. (5) for `F_1` | `ChainOfSolvents.lean` | `chainSolventFactor`, `chainOmegaHat`, `chainBHat`, `IsChainWellPosed`, `scalarEval_fundamentalPoly_zero_eq_prod` |
| Sec. 2.4, Remark (`L558-562`) | Witness where `\mathsf{Van}` is nonsingular while a `2 × 2` block-Vandermonde submatrix (`S_{i,d}`) is singular | `ChainWellPosedness.lean` | `exists_isUnit_blockVandermonde_not_isChainWellPosed` |
| Sec. 2.4, Proposition 3 (`L563-602`) | Generic nonsingularity of all chain solvent factors in Lebesgue and standard Gaussian measures | `ChainWellPosedness.lean` | `ae_isChainWellPosed_volume`, `ae_isAllCycleChainWellPosed_volume`, `ae_isAllCycleChainWellPosed_and_isUnit_blockVandermonde_pi_stdGaussianMatrix` |
| Sec. 2.4, Theorem 1 (`L608-633`) | Cyclic-reindexing chain-of-solvents product formula Eq. (11) for arbitrary `F_k` | `ChainOfSolvents.lean` | `cycleToFront`, `chainSolventFactorAt`, `chainOmegaHatAt`, `chainBHatAt`, `IsAllCycleChainWellPosed`, `scalarEval_fundamentalPoly_eq_prod` |
| Sec. 2.5, Eq. (12) & `b = 1` (`L640-683`) | Spectral gaps, amplification factors `\chi_{\mathsf{mono}}`, `\chi_{\mathsf{coef}}`, and scalar (`b = 1`) identities `\chi_{\mathsf{mono}} = 1`, `\chi_{\mathsf{coef}} \le 1` | `FundamentalPolyGrowth.lean` | `nodeBlockGap`, `crossBlockGap`, `chiMono`, `chiCoef`, `chiMono_eq_one_of_b_eq_one`, `chiCoef_le_one_of_b_eq_one`, `chiMono_le_sup_cond_chainOmegaHat` |
| Sec. 2.5, Theorem 2 (Eq. (13), `L687-710`) | Lambda-matrix interpolation operator-norm bound and exterior growth bound via `\chi_{\mathsf{mono}} \chi_{\mathsf{coef}}` | `FundamentalPolyGrowth.lean` | `thm_interpolation_expansion`, `thm_interpolation_norm_le`, `l2OpNorm_scalarEval_fundamentalPoly_le_of_not_mem_Icc`, `thm_interpolation_growth_eq_Gd` |
| Sec. 3.1, Theorem 3 (Eq. (16), `L738-884`) | Deterministic, almost-sure, and `1 - 4\delta` Gaussian tail structural bounds for `\tan\angle(\mathsf{range}(Q), \mathcal{K}_d(A,\Omega)) \le c_\Omega G_d` (plus disproofs at `L783, L790`) | `GaussianMatrixTails.lean`, `MainTheorem.lean`, `ErrataGaussianWishartPrelims.lean`, `ErrataGaussianCounterexamples.lean` | `blockConditionFactor`, `clusterPolyGrowth`, `measureReal_blockConditionFactor_sq_gt_le`, `thm_sb_structural_deterministic`, `thm_sb_ae_structural`, `thm_sb_tail_bound`, `erratum_upper_tail_log_div_two`, `erratum_cOmega_sq_missing_fourth_power` |
| Sec. 3.1, Multiplicity & Augmentation (`L887-898`) | Necessity of multiplicity `\le b` (`\dim(\mathsf{range}(\widetilde{Q}) \cap \mathcal{K}_\ell) \le b`) and subspace augmentation when target count is not a multiple of `b` | `BlockTwoVandermonde.lean`, `TwoBlockEquivalence.lean` | `finrank_inf_blockKrylovSubspace_le`, `not_range_le_blockKrylovSubspace_of_lt`, `exists_finrank_inf_lt_finrank_proj_fin_two`, `thm_sb_augment_subspace` |
| Sec. 3.2, Eq. (13) (`L902-906`) | Bound `G_d \le (\chi_{\mathsf{mono}} \chi_{\mathsf{coef}} / \mathsf{relgap})^{d-1}` | `MainTheorem.lean` | `clusterPolyGrowth_le_chi_div_relgap` |
| Sec. 3.2, Conjecture 1 (`L908-911`) | Conjectured spectrum-independent Gaussian tail bound on `\chi_{\mathsf{mono}} \chi_{\mathsf{coef}}` and unconditional proof at `b = 1` | `ConjectureAndApplications.lean` | `ClusterRobustnessChiConjectureAt`, `ClusterRobustnessChiConjecture`, `clusterRobustnessChiConjectureAt_one` |
| Sec. 3.2, Corollary of Conjecture 1 & Remark 2 (`L916-928`) | Conditional cluster-robustness bound `(c_{b,d,n} / \mathsf{relgap})^{d-1}` valid for both exterior and interior clusters without cluster-complement gap dependence | `ConjectureAndApplications.lean`, `TwoBlockEquivalence.lean` | `conj_sb_of_chiConjecture`, `rmk_sb_exterior_and_interior` |
| Sec. 3.2.2, Lemma 4 (`L1016-1079`) | Two-sided golden-ratio singular-value equivalence between `\|(B_1 - B_2)^{-1}\|^2` and `\|\mathsf{Van}^{-1}\|^2` for `d = 2` | `BlockTwoVandermonde.lean` | `sq_l2OpNorm_inv_blockVandermondeTwo_bounds`, `sq_l2OpNorm_inv_blockVandermondeTwoProd_bounds` |
| Sec. 3.2.2, Diagnostic Equivalence & Intrinsic Sylvester Factorization (`L1081-1115`) | High-probability equivalence between `\tan\angle(\mathsf{range}(Q), \mathcal{K}_2(A,\Omega))` and `\|\mathsf{Van}^{-1}\|`, and intrinsic Sylvester operator factorization | `TwoBlockEquivalence.lean`, `ConjectureAndApplications.lean` | `sec3_twoBlock_van_perp_diag`, `sec3_twoBlock_tan_equiv`, `intrinsic_sylvester_factorization`, `intrinsic_sylvester_scalar_cancel` |
| Sec. 3.2.3, Eigenvalue Application (`L1120-1132`) | Chebyshev subspace acceleration `[Kressner2024, Lem. 3.4]`, conditional eigenvalue application bound, and unconditional `d = 1` bound | `BlockKrylov.lean`, `ConjectureAndApplications.lean` | `chebReal`, `tan_principalAngles_zero_blockKrylovSubspace_le_cheb`, `cor_eig_of_chiConjecture`, `cor_eig_d_eq_one_unconditional` |
| Sec. 3.2.3, Low-Rank Application (`L1134-1154`) | Rayleigh–Ritz low-rank approximation and Ritz-value accuracy `[Meyer2023, Thm. 2]` (`(1+\epsilon)` spectral & Frobenius bounds + `\epsilon\sigma_{bd+1}^2` Ritz accuracy) | `LowRankRitzBasics.lean`, `LowRankKrylovBounds.lean`, `LowRankSylvesterBound.lean`, `LowRankKrylov.lean`, `ConjectureAndApplications.lean` | `topRitzVectors`, `meyer_lowRank_and_ritz_of_tan_le`, `cor_lr_of_chiConjecture`, `meyer_lowRank_and_ritz_finThree_witness` |

## Module Architecture

1. `MatrixPolyEval.lean` — Right-coefficient matrix polynomials, lambda-matrices, Lemma 1, generalized Bézout factorization, and Lemma 2.
2. `BlockTwoVandermonde.lean` — `2 × 2` block Vandermonde LU inverse bounds (Lemma 4), disjoint-spectrum singular witness, and eigenspace-Krylov rank intersection bounds.
3. `BlockVandermonde.lean` — General `d × d` block Vandermonde matrices, Proposition 1, Proposition 2, and non-uniqueness witness under `1 ≤ i ≠ j ≤ d`.
4. `ChainOfSolvents.lean` — Chain-of-solvents recurrence (under `IsChainWellPosed` requiring `IsUnit (\Omega i)` and `IsUnit S_{i,d}`), Lemma 3, Theorem 1, and the `d = 3` ascending-product counterexample (`exists_litChainPolyZero_ne_fundamentalPoly_zero`).
5. `ChainWellPosedness.lean` — Generic Lebesgue and Gaussian well-posedness of all cyclic solvent chains and intermediate factors `S_{i,k}` (`1 \le i \le k \le d`, Proposition 3).
6. `FundamentalPolyGrowth.lean` — Spectral gaps, `\chi_{\mathsf{mono}}`/`\chi_{\mathsf{coef}}`, scalar (`b = 1`) reductions, and Theorem 2.
7. `GaussianMatrixTails.lean` — Non-asymptotic Gaussian spectral-norm and Wishart smallest-eigenvalue tails (`p = 0` Householder marginal), orthogonal block slicing, and repaired `c_\Omega^2` tail bound.
8. `BlockKrylov.lean` — Block Krylov subspaces, Zhu–Knyazev block tangent identity, and Chebyshev subspace acceleration.
9. `LowRankRitzBasics.lean` — Rayleigh–Ritz Gram projections, `topRitzVectors`, orthonormal Krylov bases, and Frobenius/operator norm foundations.
10. `LowRankKrylovBounds.lean` — Ky Fan / Rayleigh–Ritz interlacing, Chebyshev exponential growth bounds, and subcolumn orthogonal decompositions.
11. `LowRankSylvesterBound.lean` — Chebyshev polynomial lifts and spectral-gap Sylvester commutator perturbation bound.
12. `LowRankKrylov.lean` — Deterministic `(1 + \epsilon)` spectral-norm, `(1 + \epsilon)` Frobenius-norm, and `\epsilon \sigma_k^2` Ritz-value theorem (`meyer_lowRank_and_ritz_of_tan_le`).
13. `MainTheorem.lean` — Cluster polynomial growth `G_d` and Theorem 3 (deterministic, almost-sure, and `1 - 4\delta` tail bounds).
14. `TwoBlockEquivalence.lean` — Subspace augmentation, exterior/interior cluster instantiations (Remark 2), `d = 2` Vandermonde equivalence, and `Fin 6` witness.
15. `ErrataGaussianWishartPrelims.lean` — Gaussian upper-tail disproof (`erratum_upper_tail_log_div_two`) and `p = 0` Wishart Householder reduction preliminaries.
16. `ErrataGaussianCounterexamples.lean` — Disproof of the unpowered `c_\Omega^2` tail formula (`erratum_cOmega_sq_missing_fourth_power`).
17. `ConjectureAndApplications.lean` — Intrinsic Sylvester factorization (Section 3.2.2), Conjecture 1 (with `b = 1` proof), Corollary of Conjecture 1, and Section 3.2.3 eigenvalue and low-rank applications.
