# Faster Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kanata Oowada and Hideaki Iiduka,
*Faster Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size*,
`arXiv:2501.18164v6` (https://arxiv.org/abs/2501.18164).

## Formalization Notes

- **Paper**: *Faster Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size*
- **Authors**: Kanata Oowada, Hideaki Iiduka
- **Source Version**: `arXiv:2501.18164v6` (https://arxiv.org/abs/2501.18164)

### 1. Missing Factor `1 / 2` in Appendix C Gradient Formulas (`main.tex` lines 520–531)

- **Source location**: `main.tex` (`arXiv:2501.18164v6`), Appendix C, proof of Proposition 1, lines 520–531.
- **Note**: In the proof of Proposition 1 for $f(w) = \frac{1}{N}\sum_{j=1}^N \sqrt{|\langle x_j, w\rangle|}$, the displayed partial-derivative step omits the scalar factor $\frac{1}{2}$ from $\frac{d}{du}\sqrt{|u|} = \frac{1}{2}\mathrm{Sign}(u)|u|^{-1/2}$ ($u \neq 0$), writing
  $$\nabla f(w) = \frac{1}{N}\sum_{j=1}^N \mathrm{Sign}(\langle x_j, w\rangle)|\langle x_j, w\rangle|^{-1/2} x_j$$
  and consequently
  $$\mathrm{grad} f(w) = \frac{1}{N}\sum_{j=1}^N \mathrm{Sign}(\langle x_j, w\rangle)|\langle x_j, w\rangle|^{-1/2}(I - ww^\top)x_j$$
  instead of the exact prefactor $\frac{1}{2N}$.
- **Counterexample**: Formalized in `Papers.arxiv_2501_18164.prop11_displayed_grad_factor_counterexample` (`Papers/arxiv_2501_18164/BenchmarkProblems.lean`) on the unit circle $S^1 \subset \mathbb{R}^2$ (`n = 1`, `N = 1`, `x_0 = e_0`, `w = (e_0 + e_1) / √2`), where $\langle x_0, w\rangle \neq 0$ holds and the true ambient Riemannian gradient differs from the displayed $\frac{1}{N}$ expression by the factor $\frac{1}{2}$.
- **Resolution**: `Papers.arxiv_2501_18164.mvfderiv_coe_mgradient_sphereSqrtInnerObj` establishes the exact prefactor `(2 * (N : ℝ))⁻¹`. Proposition 1 itself (`Papers.arxiv_2501_18164.unbounded_mgradient_sphereSqrtInnerObj`) remains valid because the positive prefactor $\frac{1}{2N}$ still diverges as the orthogonal projection scale $t \to \infty$.

### 2. Asymptotic Failure of Unconditional $O(\epsilon^{-2})$ Increasing-BS SFO Complexity (`main.tex` lines 332–334 & 471–478)

- **Source location**: `main.tex` (`arXiv:2501.18164v6`), Section 4.3 Theorem 7 (lines 332–334) and Appendix A.1 (lines 471–478).
- **Note**: Theorem 7 states unconditionally for $\epsilon > 0$ that the SFO complexity for achieving $\|G_T\|^2 < \epsilon^2$ under an increasing batch size is $O(\epsilon^{-2})$, derived in Appendix A.1 from the fixed-$M$, dynamic-$K$ formula
  $$K = \frac{\tilde{Q}_1}{M\epsilon^2 - \tilde{Q}_3 \sigma^2 b_0^{-1}}, \qquad \mathrm{SFO}_\epsilon^{\mathrm{incr}} = \frac{b_0(\gamma^M - 1)}{\gamma - 1}\frac{\tilde{Q}_1}{M\epsilon^2 - \tilde{Q}_3 \sigma^2 b_0^{-1}}.$$
  This formula does not yield $O(\epsilon^{-2})$ complexity as $\epsilon \to 0^+$:
  1. On a genuine RSGD instance satisfying all standing assumptions of Theorems 3, 4, and 7 (`quadRealObj`, `quadRealComp σ`, `realAddRetraction` on `(ℝ, 𝓘(ℝ, ℝ))` with `L_r = 1`, `f_star = 0`, `x₀ = 1`, and constant learning rate `constLR η_max`, `0 < η_max < 2`), for fixed $M \ge 1$ and $b_0 > 0$, whenever $\epsilon > 0$ lies below the non-empty threshold $\epsilon^2 < \min(1, \frac{\eta_{\max}^2 \sigma^2}{b_0 \gamma^{M-1}}, \frac{\tilde{Q}_3 \sigma^2}{b_0 M})$, both $K = \text{stepPerPhaseEps}$ and $\mathrm{SFO}_\epsilon^{\mathrm{incr}}$ become strictly negative, the Theorem 4 convergence bound remains strictly above $\epsilon^2$, **and** every phase length $K > 0$ violates $\|G_{MK}\|^2 < \epsilon^2$ ($\epsilon^2 < \mathrm{minExpectedGradNormSq}$).
  2. Even if $M \ge 1$ and $b_0 > 0$ are allowed to scale arbitrarily with $\epsilon$ subject to the positivity condition $\tilde{Q}_3 \sigma^2 b_0^{-1} < M\epsilon^2$, on the same grounded RSGD witness one has $b_0 > \tilde{Q}_3 \sigma^2 / (M\epsilon^2)$ and $0 < M\epsilon^2 - \tilde{Q}_3 \sigma^2 b_0^{-1} < M\epsilon^2$, which for every $\gamma \ge 2$ forces the universal lower bound
     $$\mathrm{SFO}_\epsilon^{\mathrm{incr}} > \frac{3}{4} \frac{\tilde{Q}_1 \tilde{Q}_3 \sigma^2}{\epsilon^4} > \frac{3}{4} \frac{\tilde{Q}_1 \tilde{Q}_{3,\mathrm{base}} \sigma^2}{\epsilon^4} = \Omega(\epsilon^{-4}),$$
     and more generally for every $\gamma > 1$ forces $\mathrm{SFO}_\epsilon^{\mathrm{incr}} > \min\bigl(1, \frac{\gamma - 1}{4}\bigr)\frac{\tilde{Q}_1 \tilde{Q}_3 \sigma^2}{\epsilon^4} = \Omega(\epsilon^{-4})$.
- **Counterexamples / Disproofs**: Formalized on genuine RSGD trajectories in `Papers/arxiv_2501_18164/SFOComplexity.lean` via `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample`, `Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four`, and `le_minExpectedGradNormSq_quadRealComp` (using `expectedGradNormSq_quadRealComp_succ` from `Papers/arxiv_2501_18164/DecayConvergence.lean`), together with the algebraic formulas `stepPerPhaseEps_neg_of_lt`, `sfoIncrExpEps_neg_of_lt`, `incr_bound_gt_eps_sq_of_lt`, `sfoIncrExpEps_gt_inv_pow_four`, and `sfoIncrExpEps_gt_inv_pow_four_of_one_lt`.
- **Resolution**: The $O(\epsilon^{-2})$ upper bound holds strictly in the non-asymptotic regime $2 \tilde{Q}_3 \sigma^2 b_0^{-1} \le M\epsilon^2$ (matching the finite-horizon experimental discussion in Remark 1), formalized in `sfoIncrExpEps_le_inv_sq`, `sfoComplexity_const_vs_incr`, `rsgd_expGrowthBSNat_totalSFO_le_add_one` (all $\epsilon > 0$), `rsgd_expGrowthBSNat_totalSFO_le_inv_sq` ($\epsilon^2 \le 1$), and the end-to-end discrete trajectory theorems `rsgd_expGrowthBSNat_{constLR,cosineAnnealingLR,polyDecayLR}_sfo_complexity`.

### 3. Displayed Inequalities in Appendix D.2 (`main.tex` lines 697 & 767–775)

- **Source location**: `main.tex` (`arXiv:2501.18164v6`), Appendix D.2 (proof of Theorem 3), lines 697 and 767–775.
- **Discrepancy (a) — Missing factor `2` in diminishing-LR display (line 697)**: The displayed bound omits the factor $2$ on $f(x_0) - f^\star$ inherited from Lemma 1, writing
  $$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2] \le \frac{f(x_0) - f^\star}{(2 - L_r \eta_{\max})\eta_{\max}}\frac{1}{\sqrt{T}} + \frac{L_r \eta_{\max}}{2 - L_r \eta_{\max}}\frac{\sigma^2}{b}\frac{1 + \log T}{\sqrt{T}}.$$
  - **Counterexample**: `Papers.arxiv_2501_18164.appendixD2_diminishingLR_missing_factor_two_counterexample` (`Papers/arxiv_2501_18164/DecayConvergence.lean`) on $\mathbb{R}$ with $f(x) = \frac{1}{2}x^2$, $L_r = 1$, $f^\star = 0$, $\sigma = 1$, $x_0 = 1$, $\eta_{\max} = 1$, $b = 10$, and $T = 1$, where all standing assumptions hold while the printed RHS equals $\frac{3}{5} < 1 = \min_t \mathbb{E}[\|\mathrm{grad} f(x_t)\|^2]$.
  - **Resolution**: `rsgd_constBS_diminishingLR` proves the amended bound with the exact factor $2(f(x_0) - f^\star)$.
- **Discrepancy (b) — Polynomial-decay $\eta_{\min} T$ typo and spurious $(\eta_{\max}^2 - \eta_{\min}^2)$ factor (lines 767–775)**: Lines 767–769 write $\eta_{\min} T$ instead of $\eta_{\min}^2 T$ in the expansion of $\sum_{t=0}^{T-1} \eta_t^2$, and line 775 inserts a spurious factor $(\eta_{\max}^2 - \eta_{\min}^2)$ into the second term:
  $$\frac{L_r(p+1)(\eta_{\max}^2 - \eta_{\min}^2)}{(2 - L_r \eta_{\max})(\eta_{\max} + p\eta_{\min})}\left(\eta_{\min} + \frac{2\eta_{\min}(\eta_{\max} - \eta_{\min})}{p + 1} + \frac{(\eta_{\max} - \eta_{\min})^2}{2p + 1}\right)\frac{\sigma^2}{b}.$$
  - **Counterexamples**: `Papers.arxiv_2501_18164.appendixD2_polyDecayLR_sq_sum_counterexample` disproves the printed $\sum \eta_t^2$ bound of lines 767–768 at $\eta_{\min} = \frac{3}{2}$, $\eta_{\max} = \frac{7}{4}$, $p = 1$, $T = 10$; and `Papers.arxiv_2501_18164.appendixD2_polyDecayLR_refined_bound_counterexample` disproves the printed line-775 inequality under all standing assumptions on $\mathbb{R}$ with $f(x) = \frac{1}{2}x^2$, $L_r = 1$, $f^\star = 0$, $\sigma = 10$, $x_0 = 3$, $\eta_{\min} = \frac{1}{5}$, $\eta_{\max} = \frac{1}{4}$, $p = 1$, $b = 1$, and $T = 10$ (where $\min_t \mathbb{E}[\|\mathrm{grad} f(x_t)\|^2] \ge 9$ while the printed line-775 RHS is strictly less than $5$).
  - **Resolution**: `sum_range_polyDecayLR_sq_le_refined` (`LearningRateSchedules.lean`) and `rsgd_constBS_polyDecayLR_refined` (`DecayConvergence.lean`) prove the repaired refined bound with $\eta_{\min}^2$ and without the spurious $(\eta_{\max}^2 - \eta_{\min}^2)$ factor. Theorem 3 itself remains valid.

### 4. Floor Exponent $\underline{a}^{\lfloor c \rfloor}$ in Appendix D.3 (`main.tex` line 848)

- **Source location**: `main.tex` (`arXiv:2501.18164v6`), Appendix D.3 (proof of Theorem 4), lines 843–850.
- **Note**: Defining $\underline{a} \coloneq \min(a, b_0)$ for $a, b_0 > 0$ and $c > 1$, line 848 writes
  $$\sum_{m=0}^{M} \frac{K}{(am + b_0)^c} \le \frac{K}{\underline{a}^{\lfloor c \rfloor}} \sum_{m=0}^{M} \frac{1}{(m + 1)^c} \le \frac{K \zeta(c)}{\underline{a}^{\lfloor c \rfloor}}.$$
  Because $\underline{a}^c \ge \underline{a}^{\lfloor c \rfloor}$ holds if and only if $\underline{a} \ge 1$ (when $c \notin \mathbb{Z}$), this floor-exponent bound requires the additional condition $1 \le \min(a, b_0)$ and can fail when $0 < \min(a, b_0) < 1$ and $c \notin \mathbb{Z}$.
- **Counterexample**: Formalized in `Papers.arxiv_2501_18164.appendixD3_floor_exponent_counterexample` (`Papers/arxiv_2501_18164/DecayConvergence.lean`) at $a = b_0 = \frac{1}{10}$, $c = \frac{3}{2}$, $K = 1$, and $T = 1$, where $\sum_{t=0}^{0} b_t^{-1} = 10\sqrt{10} > 31 > 30 > \frac{K\,\mathrm{Re}\,\zeta(c)}{(\min(a, b_0))^{\lfloor c \rfloor}}$.
- **Resolution**: The formalization proves both the unconditional sharp bound with exact exponent $(\min(a, b_0))^c$ for all $a, b_0 > 0, c > 1$ (`sum_range_inv_polyGrowthBS_le`, `rsgd_polyGrowthBS_*`, `rsgd_warmup_polyGrowthBS_*`) and the literal floor-exponent bound with $(\min(a, b_0))^{\lfloor c \rfloor}$ under $1 \le \min(a, b_0)$ (`sum_range_inv_polyGrowthBS_le_natFloor`, `rsgd_polyGrowthBS_*_natFloor`, `rsgd_warmup_polyGrowthBS_*_natFloor`). Theorem 4 and Theorem 8 themselves remain valid.

### 5. Warm-Up Variance Accumulation and Coefficients in Appendix D.5 (`main.tex` lines 1127–1168)

- **Source location**: `main.tex` (`arXiv:2501.18164v6`), Appendix D.5 (proof of Theorem 9), lines 1127, 1141, 1155, and 1168 (and lines 1087 & 1161).
- **Note**:
  1. The displays at lines 1127, 1141, 1155, and 1168 bound $\min_{t \in \{T_w, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]$ using $f(x_0) - f^\star$ without the $T$-independent warm-up variance accumulation $\frac{L_r \eta_{\max}^2 T_w \sigma^2}{b}$ incurred over $[0, T_w)$ (relying on the remark at line 646 that $(\mathbb{E}[f(x_t)])$ is decreasing, whereas Lemma 2 only gives $\mathbb{E}[f(x_{t+1})] \le \mathbb{E}[f(x_t)] + \frac{L_r \sigma^2 \eta_t^2}{2 b_t} - \eta_t(1 - \frac{L_r \eta_t}{2})\mathbb{E}[\|\mathrm{grad} f(x_t)\|^2]$).
  2. Line 1168 prints a looser factor $2 L_r (p + 1) \eta_{\max}^2$ in its constant variance term, implied by the sharper proved coefficient $L_r (p + 1) \eta_{\max}^2$. Additionally, lines 1087 and 1161 contain a minor typographical parenthesization $(\eta_{\max}^2 - \eta_{\min})^2$ in the intermediate expansion of $\eta_t^2$ (unused in the bound $\eta_t^2 \le \eta_{\max}^2$).
- **Resolution**: In `Papers/arxiv_2501_18164/WarmupConvergence.lean`, every `rsgd_warmup_constBS_*` theorem proves both the rigorous full-horizon bound (including the $T$-independent warm-up variance term over $[0, T_w)$) and the exact post-warm-up window bound starting from $\mathbb{E}[f(x_{T_w})] - f^\star$ (matching the printed structure without warm-up variance). Theorem 6 and Theorem 9 themselves remain valid.

### 6. Stiefel Matrix Dimension Typo in Section 4.1 (`main.tex` line 271)

- **Source location**: `main.tex` (`arXiv:2501.18164v6`), Section 4.1, line 271.
- **Note**: For data vectors $x_j \in \mathbb{R}^n$ and $r \le n$, line 271 writes
  $$\mathrm{St}(r, n) \coloneq \{U \in \mathbb{R}^{r \times n} \mid U^\top U = I_n\}$$
  while simultaneously forming $U U^\top x_j$ in the objective $f(U) \coloneq \frac{1}{N}\sum_{j=1}^N \|x_j - U U^\top x_j\|^2$, and later writing $U \in \mathbb{R}^{n \times r}$ and $\mathrm{Gr}(r, n) \coloneq \mathrm{St}(r, n)/\mathrm{O}(r)$ in Section 4.2 (line 297). Whenever $r < n$ (including both PCA benchmarks $(N, n, r) = (7200, 1024, 10)$ and $(60000, 784, 10)$), the literal set $\{U \in \mathbb{R}^{r \times n} \mid U^\top U = I_n\}$ is empty because $\mathrm{rank}(U^\top U) \le r < n = \mathrm{rank}(I_n)$.
- **Lean 4 counterexample and formalization**: Formalized in `Papers.arxiv_2501_18164.stiefel_transpose_shape_empty_of_lt` (`Papers/arxiv_2501_18164/BenchmarkProblems.lean`).
- **Resolution**: `Matrix.stiefelMatrixSet (Fin n) (Fin r)` (`Uᵀ * U = I_r` for `U ∈ ℝ^{n × r}`), `mem_stiefelMatrixSet_iff_mem_stiefel`, `pcaStiefelObj`, and `pcaObj` formalize the well-typed $n \times r$ orthonormal-column Stiefel manifold consistent with $U U^\top x_j$ and Section 4.2.

## Source & Attribution

- **Title**: *Faster Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size*
- **Author(s)**: Kanata Oowada, Hideaki Iiduka
- **Copyright**: Copyright © 2025 Kanata Oowada, Hideaki Iiduka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18164 (`arXiv:2501.18164v6`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory provides a `sorry`-free formalization of the mathematical definitions, lemmas,
propositions, theorems, benchmark manifold formulations, and appendix analyses of
`arXiv:2501.18164v6`, proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms. Six source discrepancies are formally resolved and
documented upfront here and in `## Formalization Notes`:

- **Section 4.3 Theorem 7 / Appendix A.1 (Asymptotic $O(\epsilon^{-2})$ claim)**: The unconditional
  $O(\epsilon^{-2})$ increasing-batch-size SFO complexity claim for $\epsilon > 0$ fails as
  $\epsilon \to 0^+$: on a genuine RSGD trajectory (`quadRealObj`, `quadRealComp`,
  `realAddRetraction`, `constLR`), for fixed $(M, b_0)$ the Appendix A.1 formulas become negative,
  the Theorem 4 bound exceeds $\epsilon^2$, and **every** $K > 0$ fails to reach
  `minExpectedGradNormSq < ε ^ 2` once $\epsilon^2 < \mathrm{epsBound}$
  (`Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample`,
  `stepPerPhaseEps_neg_of_lt`, `sfoIncrExpEps_neg_of_lt`, `incr_bound_gt_eps_sq_of_lt`), and even
  when $(M, b_0)$ vary with $\epsilon$ the Appendix A.1 formula satisfies a universal
  $\Omega(\epsilon^{-4})$ lower bound for all $\gamma > 1$
  (`Papers.arxiv_2501_18164.rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four`,
  `sfoIncrExpEps_gt_inv_pow_four`, `sfoIncrExpEps_gt_inv_pow_four_of_one_lt`). The $O(\epsilon^{-2})$
  upper bound holds in the non-asymptotic regime $2 \tilde{Q}_3 \sigma^2 b_0^{-1} \le M \epsilon^2$
  (`sfoIncrExpEps_le_inv_sq`, `sfoComplexity_const_vs_incr`,
  `rsgd_expGrowthBSNat_*_sfo_complexity`), matching Remark 1's finite-horizon experimental
  discussion.
- **Section 4.1 (`main.tex` line 271) Stiefel matrix shape typo**: The paper writes
  $\{U \in \mathbb{R}^{r \times n} \mid U^\top U = I_n\}$ while forming $U U^\top x_j$; for all
  $r < n$ this set is empty (`stiefel_transpose_shape_empty_of_lt`), and the formalization uses the
  well-typed $n \times r$ orthonormal-column Stiefel manifold `Matrix.stiefelMatrixSet (Fin n) (Fin r)`.
- **Appendix C Proposition 1 (`main.tex` lines 520–531)**: The intermediate gradient display omits
  the `1 / 2` power-rule factor (`prop11_displayed_grad_factor_counterexample`);
  `mvfderiv_coe_mgradient_sphereSqrtInnerObj` establishes the exact prefactor `(2 * N)⁻¹`, and
  Proposition 1 (`unbounded_mgradient_sphereSqrtInnerObj`) holds unchanged.
- **Appendix D.2 (`main.tex` lines 697 & 767–775)**: Proof displays omit a factor `2` on
  $f(x_0) - f^\star$ for diminishing LR and contain polynomial-decay typos (`η_min * T`, spurious
  `η_max^2 - η_min^2` factor); all three are shown not to hold as stated via counterexamples
  (`appendixD2_*_counterexample`) and replaced by sharp proved bounds (`rsgd_constBS_diminishingLR`,
  `rsgd_constBS_polyDecayLR_refined`), leaving Theorem 3 valid.
- **Appendix D.3 (`main.tex` line 848)**: Replacing $\underline{a}^c$ by $\underline{a}^{\lfloor c \rfloor}$
  requires $1 \le \min(a, b_0)$ (`appendixD3_floor_exponent_counterexample`); both the
  unconditional exact-exponent $c$ bounds and the $1 \le \min(a, b_0)$ floor-exponent bounds are
  proved, leaving Theorem 4 valid.
- **Appendix D.5 (`main.tex` lines 1127–1168)**: Proof displays omit the $T$-independent warm-up
  variance accumulation over $[0, T_w)$ when writing $f(x_0) - f^\star$ and print a looser factor
  `2` at line 1168; each `rsgd_warmup_constBS_*` theorem proves both the rigorous full-horizon
  bound and the post-warm-up window bound from $\mathbb{E}[f(x_{T_w})] - f^\star$, leaving
  Theorems 6 and 9 valid.

All 28 empirical loss and gradient-norm figures in the paper are experimental dataset plots
outside the formal theorem scope.

The paper analyzes **Riemannian Stochastic Gradient Descent (RSGD)** for minimizing a smooth
objective $f : \mathcal{M} \to \mathbb{R}$ on a finite-dimensional Riemannian manifold
$\mathcal{M}$ using a retraction $R : T\mathcal{M} \to \mathcal{M}$ and stochastic minibatch
Riemannian gradients
$$\mathrm{grad} f_B(x_t) = \frac{1}{b_t} \sum_{i=1}^{b_t} \mathrm{grad} f_{\xi_{t, i}}(x_t), \qquad x_{t+1} = R_{x_t}(-\eta_t \mathrm{grad} f_{B_t}(x_t)).$$

Under retraction $L_r$-smoothness (Assumption 1) and unbiased component gradients with bounded
variance $\sigma^2$ (Assumption 2) over a probability distribution $\Pi$ (`PMF (Fin N)`), the
formalization establishes:

1. **Retractions, Retraction Smoothness, and Minibatch Variance Reduction (Section 2 & Appendix D)**:
   - Formalization of retractions (`IsRetraction`, Definition 1) via `HasMFDerivAt` and proof that
     the Riemannian exponential map is a retraction (`isRetraction_riemannianExp`).
   - Formalization of retraction $L_r$-smoothness (`IsRetractionSmooth`, Assumption 1) and
     verification from Riemannian Lipschitz gradient bounds along geodesics
     (`isRetractionSmooth_riemannianExp_of_hasRiemannianLipschitzGrad`, Boumal Corollary 10.54).
   - Empirical risk `empiricalRisk`, finite expectations/variances on `PMF (Fin N)`, bounded
     variance estimators (`IsBoundedVarianceEstimator`, Assumption 2), and uniform empirical-risk
     verification (`isBoundedVarianceEstimator_uniformFintype` on `PMF.uniformFintype (Fin N)`).
   - Product-distribution minibatch variance reduction
     $\mathbb{E}[\|\mathrm{grad} f_B(x) - \mathrm{grad} f(x)\|_x^2] = \frac{1}{b}\mathbb{V}(\mathrm{grad} f_\xi(x)) \le \frac{\sigma^2}{b}$
     (`expectBatch_norm_sub_minibatchGrad_sq_eq`, `expectBatch_norm_sub_minibatchGrad_sq_le`).
2. **RSGD Trajectory, Descent Lemma, and Underlying Convergence (Section 2–3 & Appendix D.1)**:
   - RSGD trajectory (`rsgdIter`, `rsgdExpect`), discrete cumulative SFO count (`totalSFO`),
     one-step descent (`rsgd_descent_lemma`, Lemma 2), and the underlying convergence bound
     (`rsgd_underlying_analysis`, Lemma 1, plus windowed variants).
3. **Learning-Rate and Batch-Size Schedules (Section 3.1–3.3 & Appendix D.2–D.3)**:
   - Constant (`constLR`), diminishing (`diminishingLR`), cosine annealing (`cosineAnnealingLR`),
     and polynomial decay (`polyDecayLR`) learning rates, shifted post-warm-up decay schedules
     (`cosineAnnealingDecayFrom`, `polyDecayFrom`), and warm-up growth schedules (`expGrowthLR`,
     `polyGrowthLR`, `warmupSchedule`), together with closed-form cosine sum
     `sum_range_cos_div_mul_pi` and integral/Riemann-sum bounds for $\sum \eta_t$ and
     $\sum \eta_t^2$.
   - Constant (`constBS`), exponential (`expGrowthBS`, `expGrowthBSNat`, `expGrowthBSCeil`), and
     polynomial (`polyGrowthBS`, `polyGrowthBSNat`, `polyGrowthBSCeil`) batch-size schedules,
     block-ceiling identities (`mul_ceil_div_eq_of_mem_Ico`,
     `expGrowthBS_eq_zpow_mul_ceil_of_mem_Ico`, `polyGrowthBS_eq_mul_ceil_rpow_of_mem_Ico`), the
     real-axis Riemann zeta function `(riemannZeta (c : ℂ)).re` (series identity, antitonicity,
     and limit `1` as $c \to \infty$), and finite-horizon reciprocal batch-size sum bounds (9)–(10).
4. **Convergence Analyses in Cases (i)–(iv) (Section 3.1–3.4 & Appendices D.2–D.5)**:
   - **Case (i), Theorem 3**: Constant batch size $b$ with decaying learning rates, yielding
     $O(T^{-1} + b^{-1})$ for constant, cosine annealing, and polynomial decay learning rates and
     $O(T^{-1/2} \log T)$ for diminishing learning rates.
   - **Case (ii), Theorem 4**: Exponentially or polynomially increasing batch sizes with decaying
     learning rates, eliminating the persistent $\sigma^2/b$ variance floor to achieve $O(T^{-1})$
     convergence (and $O(T^{-1/2})$ for diminishing learning rates), stated both with exact
     exponent $c$ ($a, b_0 > 0, c > 1$) and floor exponent $\lfloor c \rfloor$ ($1 \leq \min(a, b_0)$).
   - **Case (iii), Theorems 5 and 8**: Exponentially or polynomially increasing batch sizes with
     warm-up followed by decaying learning rates, achieving $O((T - T_w)^{-1})$ (and
     $O((\sqrt{T+1} - \sqrt{T_w+1})^{-1})$ for diminishing decay) across general bounded warm-ups
     and concrete `expGrowthLR`/`polyGrowthLR` schedules with all four decay parts.
   - **Case (iv), Theorems 6 and 9**: Constant batch size with warm-up followed by decaying
     learning rates, separating the full-horizon bound (from $f(x_0) - f^\star$) from the
     post-warm-up window bound (from $\mathbb{E}[f(x_{T_w})] - f^\star$), across general bounded
     warm-ups and concrete `expGrowthLR`/`polyGrowthLR` schedules with all four decay parts.
5. **SFO Complexity and Hyperparameter Trade-Offs (Section 4.3, Theorem 7, Remark 1, Appendices A–B)**:
   - Continuous and end-to-end discrete trajectory proof that the critical constant batch size
     $b^\star = 2 Q_2 \sigma^2 / \epsilon^2$ yields $O(\epsilon^{-4})$ SFO complexity
     (`sfoConstEps_criticalBatchSize`, `sfoConstEps_criticalBatchSize_le`,
     `rsgd_constBS_*_sfo_complexity`), whereas exponentially increasing batch sizes in the
     fixed-$M$, dynamic-$K$ regime achieve $O(\epsilon^{-2})$ cumulative `totalSFO` complexity in
     the non-asymptotic regime $2 Q_3 \sigma^2 / b_0 \le M \epsilon^2$
     (`sfoIncrExpEps_le_inv_sq`, `sfoComplexity_const_vs_incr`,
     `rsgd_expGrowthBSNat_*_sfo_complexity`) while certifying `minExpectedGradNormSq < ε ^ 2`.
   - Compiling asymptotic disproofs of the unconditional $O(\epsilon^{-2})$ claim in Theorem 7 /
     Appendix A.1 as $\epsilon \to 0^+$ on genuine RSGD trajectories: fixed-$(M, b_0)$
     unachievability for all $K > 0$ and formula negativity
     (`rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample`, `le_minExpectedGradNormSq_quadRealComp`,
     `stepPerPhaseEps_neg_of_lt`, `sfoIncrExpEps_neg_of_lt`, `incr_bound_gt_eps_sq_of_lt`), and
     universal $\Omega(\epsilon^{-4})$ lower bound even when $M, b_0$ vary with $\epsilon$
     (`rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four`,
     `sfoIncrExpEps_gt_inv_pow_four`, `sfoIncrExpEps_gt_inv_pow_four_of_one_lt`; see `## Formalization Notes`).
   - Derivative and monotonicity/antitonicity trade-off analyses for $\gamma$, $b_0$, and $M$
     (`monotoneOn_mSfoFactor_Ici_inv_log` on $[(\log \gamma)^{-1}, \infty)$ for any $1 < \gamma$,
     and `monotoneOn_mSfoFactor_Ici` on $[1, \infty)$ for $e \le \gamma$).
6. **Benchmark Manifold Formulations, Proposition 1, and Curved-$S^2$ Witness (Sections 4.1–4.2 & Appendix C)**:
   - PCA on the Stiefel manifold (`Matrix.stiefelMatrixSet`, canonical equivalence
     `mem_stiefelMatrixSet_iff_mem_stiefel` to `TauCeti.stiefel`, `pcaStiefelObj`, `pcaObj`,
     `pcaSubspaceDiff`, plus the `ℝ^{r × n}` shape-typo disproof `stiefel_transpose_shape_empty_of_lt`),
     LRMC on the Grassmann manifold (`lrmcMaskProj`, `lrmcGrassmannObj` on
     `TauCeti.finiteGrassmannian`, `GL (Fin r) ℝ`-invariance `lrmcFrameObj_smul`), normalized sphere
     projection retraction `sphereRetraction` (`isRetraction_sphereRetraction`), unbounded
     Riemannian gradient norm for `sphereSqrtInnerObj` (Proposition 1,
     `unbounded_mgradient_sphereSqrtInnerObj`), the `S¹` counterexample to the omitted `1/2` factor
     in Appendix C's displayed intermediate formula (`prop11_displayed_grad_factor_counterexample`),
     and a joint non-constant curved-$S^2$ non-vacuity witness (`s2_rsgd_nonconstant_witness`).

## Section-to-Module Mapping

| Source Section / Result (`arXiv:2501.18164v6`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Definition 1, Assumptions 1–2, Appendix D | `Papers/arxiv_2501_18164/RetractionEstimator.lean` | `IsRetraction`, `isRetraction_riemannianExp`, `IsRetractionSmooth`, `isRetractionSmooth_riemannianExp_of_hasRiemannianLipschitzGrad`, `empiricalRisk`, `IsBoundedVarianceEstimator`, `isBoundedVarianceEstimator_uniformFintype`, `minibatchGrad`, `expectBatch_norm_sub_minibatchGrad_sq_le` |
| Section 2 RSGD update, Section 3 Lemma 1, Appendix D Lemma 2 | `Papers/arxiv_2501_18164/UnderlyingAnalysis.lean` | `RSGDHistory`, `totalSFO`, `rsgdIter`, `rsgdExpect`, `expectedGradNormSq`, `minExpectedGradNormSq`, `rsgd_descent_lemma`, `rsgd_underlying_analysis` |
| Section 3.1 eqs. (1)–(4), Section 3.3 eqs. (7)–(8), Appendix D.2 | `Papers/arxiv_2501_18164/LearningRateSchedules.lean` | `constLR`, `diminishingLR`, `cosineAnnealingLR`, `polyDecayLR`, `expGrowthLR`, `polyGrowthLR`, `warmupSchedule`, `cosineAnnealingDecayFrom`, `polyDecayFrom`, `sum_range_cos_div_mul_pi` |
| Section 3.2 eqs. (5)–(6), Appendix D.3 eqs. (9)–(10) | `Papers/arxiv_2501_18164/BatchSizeSchedules.lean` | `constBS`, `expGrowthBS`, `expGrowthBSNat`, `expGrowthBSCeil`, `polyGrowthBS`, `polyGrowthBSNat`, `polyGrowthBSCeil`, `mul_ceil_div_eq_of_mem_Ico`, `expGrowthBS_eq_zpow_mul_ceil_of_mem_Ico`, `polyGrowthBS_eq_mul_ceil_rpow_of_mem_Ico`, `re_riemannZeta_eq_tsum`, `tendsto_re_riemannZeta_atTop`, `sum_range_inv_expGrowthBS_le`, `sum_range_inv_polyGrowthBS_le` |
| Sections 3.1–3.2 Theorems 3 & 4, Appendices D.2–D.3 | `Papers/arxiv_2501_18164/DecayConvergence.lean` | `rsgd_constBS_constLR`, `rsgd_constBS_diminishingLR`, `rsgd_constBS_cosineAnnealingLR`, `rsgd_constBS_polyDecayLR`, `rsgd_constBS_polyDecayLR_refined`, `rsgd_expGrowthBS_*`, `rsgd_polyGrowthBS_*`, `rsgd_polyGrowthBS_*_natFloor`, `quadRealObj`, `quadRealComp`, `realAddRetraction`, `expectedGradNormSq_quadRealComp_succ`, `appendixD2_*_counterexample`, `appendixD3_floor_exponent_counterexample` |
| Sections 3.3–3.4 Theorems 5–6 & 8–9, Appendices D.4–D.5 | `Papers/arxiv_2501_18164/WarmupConvergence.lean` | `rsgd_warmup_expGrowthBS_*`, `rsgd_warmup_polyGrowthBS_*`, `rsgd_expGrowthLR_expGrowthBS_*`, `rsgd_polyGrowthLR_polyGrowthBS_*`, `rsgd_warmup_constBS_*`, `rsgd_expGrowthLR_constBS_*`, `rsgd_polyGrowthLR_constBS_*` |
| Section 4.3 Theorem 7 & Remark 1, Appendices A.1 & B | `Papers/arxiv_2501_18164/SFOComplexity.lean` | `sfoConstEps`, `criticalBatchSize`, `sfoConstEps_criticalBatchSize`, `sfoConstEps_criticalBatchSize_le`, `sfoIncr`, `sfoIncrExpEps_le_inv_sq`, `sfoComplexity_const_vs_incr`, `rsgd_expGrowthBSNat_constLR_fixedM_eps_counterexample`, `rsgd_expGrowthBSNat_constLR_sfoIncrExpEps_omega_inv_pow_four`, `sfoIncrExpEps_gt_inv_pow_four_of_one_lt`, `rsgd_constBS_*_sfo_complexity`, `rsgd_expGrowthBSNat_*_sfo_complexity`, `gammaGradFactor`, `b0SfoFactor`, `mSfoFactor`, `monotoneOn_mSfoFactor_Ici_inv_log` |
| Sections 4.1–4.2, Table 3, Appendix C (Proposition 1), `S²` witness | `Papers/arxiv_2501_18164/BenchmarkProblems.lean` | `mem_stiefelMatrixSet_iff_mem_stiefel`, `pcaStiefelObj`, `pcaObj`, `pcaSubspaceDiff`, `stiefel_transpose_shape_empty_of_lt`, `lrmcMaskProj`, `lrmcGrassmannObj`, `lrmcFrameObj_smul`, `sphereRetraction`, `isRetraction_sphereRetraction`, `sphereSqrtInnerObj`, `prop11_displayed_grad_factor_counterexample`, `unbounded_mgradient_sphereSqrtInnerObj`, `s2_rsgd_nonconstant_witness` |
