# Gluon: Making Muon & Scion Great Again! (`arXiv:2505.13416v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Artem Riabinin, Egor Shulgin, Kaja Gruntkowska, and Peter Richtárik, *"Gluon: Making Muon & Scion Great Again! (Bridging Theory and Practice of LMO-based Optimizers for LLMs)"*, `arXiv:2505.13416v1`.

## Formalization Notes

The notes below record mathematical discrepancies identified between compiled statements or proof steps in `arxiv.tex` (`arXiv:2505.13416v1`) and what holds under the paper's standing hypotheses, together with compiling counterexamples and proved adjusted formulations inside `namespace Papers.arxiv_2505_13416`.

In `arxiv.tex`, `theorem`, `remark`, and `definition` share one LaTeX counter (`macros.tex`), so the source labels compile in sequence as: Theorem 1 (`theorem:1`), Theorem 2 (`theorem:3`), Theorem 3 (`theorem:1_full`), Remark 4 (`rem:det`), Theorem 5 (`theorem:1-pl`), Definition 6 (`def:contractive_compr`), Theorem 7 (`theorem:2`), and Theorem 8 (`theorem:3_appendix`).

---

### 1. Lemma 2 (`lemma:L0vsL`, `arxiv.tex` lines 511–529): Max-Norm $L$-Smoothness vs. Multi-Layer Assumption 1

* **Compiled claim**: If $f : \mathcal{S} \to \mathbb{R}$ is $L$-smooth with respect to the product max-norm $\|X\|_{\max} = \max_{i=1,\dots,p} \|X_i\|_{(i)}$, i.e. $\|\nabla f(X) - \nabla f(Y)\|_{\max\star} \leq L \|X - Y\|_{\max}$ for all $X, Y \in \mathcal{S}$, then Assumption 1 (`ass:generalized-smoothness`) holds with $L_i^0 \leq L$ and $L_i^1 = 0$ for all $i = 1, \dots, p$.
* **Note**: Assumption 1 requires $\|\nabla_i f(X) - \nabla_i f(Y)\|_{(i)\star} \leq (L_i^0 + L_i^1 \|\nabla_i f(X)\|_{(i)\star}) \|X_i - Y_i\|_{(i)}$ for arbitrary $X, Y \in \mathcal{S}$, including pairs with $X_i = Y_i$ and $X_j \neq Y_j$ ($j \neq i$). The proof at lines 524–528 restricts $Y$ to differ from $X$ only in layer $j$, which does not control cross-layer coupling for $p \geq 2$.
* **Compiling counterexample (`AuxiliaryLemmas.lean`)**: `bilinearCounterexample` ($f(X_0, X_1) = X_0 X_1$ on $\mathbb{R} \times \mathbb{R}$ with Euclidean layer norms) satisfies `IsMaxNormSmooth` with $L = 2$ (`isMaxNormSmooth_bilinearCounterexample`), yet fails `IsLayerwiseL0L1Smooth` for every choice of $(L^0, L^1)$ (`not_isLayerwiseL0L1Smooth_bilinearCounterexample`, `exists_isMaxNormSmooth_not_isLayerwiseL0L1Smooth`).
* **Adjusted formulations (`AuxiliaryLemmas.lean`)**:
  1. `dualNorm_layerGrad_sub_update_le_of_isMaxNormSmooth`: single-layer update smoothness (when $Y$ updates only coordinate $j$ of $X$).
  2. `isLayerwiseL0L1Smooth_of_isMaxNormSmooth_subsingleton`: exact implication under `[Subsingleton ι]` ($p = 1$, matching line 315 of `arxiv.tex`).
  3. `isLayerwiseL0L1Smooth_of_isMaxNormSmooth_addSeparable`: exact implication when $f(X) = \sum_i g_i(X_i)$ is additively separable across layers.

---

### 2. Remark 4 (`rem:det`, `arxiv.tex` lines 698–707): Chebyshev Comparison Between Theorems 1 and 3

* **Compiled claim**: Under $L_1^0 \geq \dots \geq L_p^0 \geq 0$ and $0 < L_1^1 \leq \dots \leq L_p^1$ (or the reverse ordering), Remark 4 applies Chebyshev's sum inequality twice to assert
  $$\frac{\sum_{i=1}^p \frac{L_i^0}{(L_i^1)^2}}{\left(\frac{1}{p} \sum_{j=1}^p \frac{1}{L_j^1}\right)^2} \leq \sum_{i=1}^p L_i^0.$$
* **Note**: When $(L_i^0)$ and $(L_i^1)$ are ordered oppositely, $(L_i^0)$ and $(1 / L_i^1)$—and likewise $(L_i^0 / L_i^1)$ and $(1 / L_i^1)$—are ordered in the **same** direction, reversing both applications of Chebyshev's sum inequality.
* **Compiling counterexample (`Deterministic.lean`)**: `remDet_chebyshev_counterexample` on `Fin 2` verifies that both $L^0 = (2, 1), L^1 = (1, 2)$ and $L^0 = (1, 2), L^1 = (2, 1)$ satisfy the stated ordering and positivity hypotheses while giving $\sum_i L_i^0 = 3 < 4 = \mathrm{LHS}$.
* **Adjusted formulations (`Deterministic.lean`)**:
  1. `remDet_le_sum_of_antitone_ratio`: proves $\mathrm{LHS} \leq \sum_i L_i^0$ under the true opposite-order conditions on $(L^0 / L^1, (L^1)^{-1})$ and $(L^0, (L^1)^{-1})$.
  2. `sum_le_remDet_of_opposite_order`: proves the valid reversed inequality $\sum_i L_i^0 \leq \mathrm{LHS}$ under the ordering stated in Remark 4.
  (The harmonic–max comparison `(hmInv)⁻¹ ≤ L1_max` at line 699 holds unconditionally and is formalized as `inv_harmonicMeanInv_le_sup'`.)

---

### 3. Theorem 7, Part 2 (`theorem:2`, `arxiv.tex` lines 949–958 & proof line 1092): Missing Expectation in Weighted Stationarity Bound

* **Compiled claim**: Part 2 of Theorem 7 (line 951, repeated in the proof at line 1092) omits the expectation $\mathbb{E}[\cdot]$ around $\|\nabla_i f(X^k)\|_{(i)\star}$, stating that after
  $$K_2 = \left\lceil \frac{2 \Delta^0 \sum_{i=1}^p \frac{L_i^0}{(L_i^1)^2}}{(1 - \zeta)^2 \varepsilon^2 \left(\frac{1}{p}\sum_{j=1}^p \frac{1}{L_j^1}\right)^2} + \frac{2 \Delta^0 (1 + \zeta)}{(1 - \zeta)^2 \varepsilon \left(\frac{1}{p}\sum_{j=1}^p \frac{1}{L_j^1}\right)} \right\rceil$$
  iterations,
  $$\min_{k=0,\dots,K_2-1} \sum_{i=1}^p \frac{\frac{1}{L_i^1}}{\frac{1}{p}\sum_{j=1}^p \frac{1}{L_j^1}} \|\nabla_i f(X^k)\|_{(i)\star} \leq \varepsilon.$$
* **Note**: With stochastic gradients satisfying Assumption 4 ($\zeta \in (0, 1)$), a sequence of unfavorable oracle draws of positive probability $(1/2)^{K_2}$ can keep $\|\nabla_0 f(X^k)\|_{(0)\star} \geq 1 > \varepsilon$ across all $k < K_2$, so the unaveraged inequality fails both pointwise and $P$-almost surely.
* **Compiling counterexample (`StochasticAdaptiveCounterexample.lean`)**: `stochAdaptive_part2_counterexample` and `forall_traj_stochAdaptive_part2_counterexample` construct a $C^\infty$ convex single-layer ($p = 1$) objective `ceObjective` on `EuclideanSpace ℝ (Fin 2)` with `l1Seminorm2`, $L^0 = ![1]$, $L^1 = ![1/1000]$, i.i.d. uniform Bernoulli noise ($\zeta = 4/5$), $X^0 = (1, 200)$, and $\varepsilon = 99/100$, showing $K_2 \leq 1540$ and $P(\mathrm{ceAllTruePrefix}\ K_2) = 2^{-K_2} > 0$, while giving a counterexample to both the pointwise and $P$-almost-sure unaveraged inequalities.
* **Adjusted formulations (`StochasticAdaptive.lean`)**:
  1. `stochAdaptive_convergence_part2_repaired` / `stochAdaptive_convergence_part2_repaired_of_pos`: restore $\mathbb{E}[\cdot]$ around $\|\nabla_i f(X^k)\|_{(i)\star}$ with the exact iteration count $K_2$ from lines 955–957.
  2. `stochAdaptive_convergence_part2_ae_repaired` / `stochAdaptive_convergence_part2_ae_repaired_of_pos`: prove the alternative $P$-almost-sure pathwise bound with $(1 + \zeta)^2$ in both numerator terms of $K_{2,\mathrm{ae}}$.

---

### 4. Theorems 2 & 8 (`theorem:3` & `theorem:3_appendix`, `arxiv.tex` lines 336–342, 1108–1123, & proof lines 1190–1196, 1203): Non-Euclidean Martingale Step & Dimension-Free Noise Bounds

* **Compiled claims**:
  - **(4a) Proof lines 1190–1196**: Claims that for martingale gradient-noise differences $\gamma_i^\tau = \nabla_i f_{\xi^\tau}(X^\tau) - \nabla_i f(X^\tau)$ satisfying $\mathbb{E}[(\gamma_i^l)^\top \gamma_i^q] = 0$ ($q < l$) and $\mathbb{E}[\|\gamma_i^\tau\|_{(i)\star}^2] \leq \sigma^2$,
    $$\mathbb{E}\left[\left\|\sum_{\tau=0}^k \beta^{(\tau+1):k} \alpha^\tau \gamma_i^\tau\right\|_{(i)\star}\right] = \sqrt{\sum_{\tau=0}^k \left(\beta^{(\tau+1):k} \alpha^\tau\right)^2 \mathbb{E}\left[\|\gamma_i^\tau\|_{(i)\star}^2\right]}.$$
  - **(4b) Theorem 8 (lines 1108–1123) and Theorem 2 (`theorem:3`, eq. (9), lines 336–342)**: State dimension-free upper bounds on $\min_{k<K} \sum_i t_i \mathbb{E}[\|\nabla_i f(X^k)\|_{(i)\star}]$ for arbitrary layer norms $\|\cdot\|_{(i)}$ in which the noise term scales linearly in $\sigma$ with only numerical and $\log K$ constants (no norm-equivalence factor depending on $\|\cdot\|_{(i)}$).
  - *(Proof-step index note, line 1203)*: Line 1203 bounds $\|S_i^\tau\|_{(i)\star} = \|\nabla_i f(X^{\tau-1}) - \nabla_i f(X^\tau)\|_{(i)\star}$ via $\|X_i^{\tau+1} - X_i^\tau\|_{(i)} \leq t_i^\tau$ rather than applying Assumption 1 at $(X^{\tau-1}, X^\tau)$ with $\|X_i^{\tau-1} - X_i^\tau\|_{(i)} \leq t_i^{\tau-1}$; adjusting the summation index in $I_2$ and $I_3$ preserves the stated numerical constants in the Euclidean case.
* **Note**: Both the equality in (4a) and even the $\leq$ direction without a norm-equivalence factor fail for non-Euclidean norms, because Frobenius orthogonality controls the Euclidean $\ell_2$ norm rather than an arbitrary dual norm $\|\cdot\|_{(i)\star}$. Passing between $\|\cdot\|_{(i)\star}$ and $\|\cdot\|_2$ introduces the finite-dimensional equivalence factor `dualNormEquivRatio (N i)`. Consequently, the dimension-free noise bounds in Theorem 8 (Parts 1 and 2) and Theorem 2 (`theorem:3`) fail on high-dimensional non-Euclidean layer norms.
* **Compiling counterexamples (`StochasticMomentumCounterexample.lean`)**:
  1. `errata_martingale_l1_counterexample` (Part 4a): on `Matrix (Fin 2) (Fin 1) ℝ` with `l1ToLinftySeminorm 2 1` (dual norm $\ell_1$), two i.i.d. uniform coordinate-signed gradient-noise steps satisfy $\mathbb{E}[\gamma_\tau] = 0$, $\mathbb{E}[\langle \gamma_1, \gamma_0 \rangle] = 0$, and $\mathbb{E}[\|\gamma_\tau\|_{(i)\star}^2] = 1$, yet for $c_0 = 1 - 2^{-1/2}$ and $c_1 = 2^{-1/2}$,
     $$\sqrt{c_0^2 + c_1^2} = \sqrt{2 - \sqrt{2}} < \frac{2 + \sqrt{2}}{4} = \mathbb{E}\left[\|c_0 \gamma_0 + c_1 \gamma_1\|_{(i)\star}\right].$$
  2. `errata_theorem8_part1_counterexample` ($K = 2^{44}$, $L^1 = ![0]$) and `errata_theorem8_part2_counterexample` ($K = 2^{48}$, $L^1 = ![1/12]$) (Part 4b): in dimension $m + 1 = 4K^2 + 1$ with layer norm $N_0(z) = |z_0| + \max_{j < m} |z_{j+1}|$ (`ceMomSeminorm`), objective $f(X) = \frac{1}{2} X_0(0)^2$, $L^0 = ![1]$, $\sigma = 2$, and uniform coordinate-perturbation noise, every hypothesis of Theorem 8 (Part 1 and Part 2, respectively) holds while $\mathrm{RHS} < 7/8 \leq \mathrm{LHS}$.
* **Adjusted formulations (`StochasticMomentum.lean`)**:
  1. `integral_dualNorm_sum_gradNoise_le`: establishes $\mathbb{E}[\|\sum_{\tau=0}^k c_\tau \gamma_i^\tau\|_{(i)\star}] \leq \mathrm{dualNormEquivRatio}(N_i)\, \sigma \sqrt{\sum_{\tau=0}^k c_\tau^2}$ for any definite seminorm $N_i$.
  2. `stochMomentum_convergence_part1_equivRatio`, `stochMomentum_convergence_part2_equivRatio`, `stochMomentum_main_rate_equivRatio`: establish Theorems 8 and 2 for general definite norms carrying `dualNormEquivRatio (N i)` on $\sigma$ (with Assumption 1 applied sharply at $(X^{\tau-1}, X^\tau)$ for $S_i^\tau$).
  3. `stochMomentum_convergence_part1_euclidean`, `stochMomentum_convergence_part2_euclidean`, `stochMomentum_main_rate_euclidean`: prove the exact unscaled paper bounds when each layer norm is Euclidean (`normSeminorm ℝ (S i)`, where `dualNormEquivRatio ≤ 1`).

## Source & Attribution

- **Title**: *Gluon: Making Muon & Scion Great Again! (Bridging Theory and Practice of LMO-based Optimizers for LLMs)*
- **Author(s)**: Artem Riabinin, Egor Shulgin, Kaja Gruntkowska, Peter Richtárik
- **Copyright**: Copyright © 2025 Artem Riabinin, Egor Shulgin, Kaja Gruntkowska, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13416 (`arXiv:2505.13416v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization notes & Repairs**: Four compiled statements/proof steps in `arXiv:2505.13416v1` (Lemma 2, Remark 4, Part 2 of Theorem 7, and the non-Euclidean noise-norm steps in Theorem 2 / Theorem 8) do not hold unconditionally as literally written; see `## Formalization Notes` for the exact compiled locations, compiling counterexamples, and proved adjusted formulations.
- **Compiled Numbering Note**: In `arxiv.tex`, the `theorem`, `remark`, and `definition` environments share a single counter, so the `.tex` labels compile in order as: Theorem 1 (`theorem:1`), Theorem 2 (`theorem:3`), Theorem 3 (`theorem:1_full`), Remark 4 (`rem:det`), Theorem 5 (`theorem:1-pl`), Definition 6 (`def:contractive_compr`), Theorem 7 (`theorem:2`), and Theorem 8 (`theorem:3_appendix`).
- **Empirical Sections**: Section 4 and Appendix E (`NanoGPT-124M` on `FineWeb`, `CNN` on `CIFAR-10`, empirical trajectory-smoothness fitting, and training plots) report empirical experiments rather than mathematical theorems and are outside the formalization scope.

## Module Map

All declarations live in `namespace Papers.arxiv_2505_13416` and are re-exported by [`Papers/arxiv_2505_13416.lean`](Papers/arxiv_2505_13416/).

| Module | Mathematical Contents & Key Declarations | Source Correspondence (`arxiv.tex`) |
|:--- |:--- |:--- |
| [`LayerNorms.lean`](Papers/arxiv_2505_13416/LayerNorms.lean) | Definite seminorms on finite-dimensional inner product spaces, norm balls (`seminormBall`), `dualNorm`, finite-dimensional norm-equivalence ratios (`dualNormEquivRatio`), and product max-norm duality (`layerMaxSeminorm`, `dualNorm_layerMaxSeminorm`). | Section 1 (product space $\mathcal{S}$), Assumption 1 (dual norm), Assumption 2 (norm equivalence), Appendix B.2 (`eq:max_norm`). |
| [`BallLMO.lean`](Papers/arxiv_2505_13416/BallLMO.lean) | Unit-ball LMO rescaling (`isLinearMinOracle_seminormBall_iff_unitBall`), fundamental LMO inner-product identity (`inner_sub_eq_neg_mul_dualNorm`), sphere attainment & strict-convexity uniqueness (`seminorm_sub_eq_of_isLinearMinOracle`, `eq_of_isLinearMinOracle_strictConvex`), and Borel-measurable selection (`canonicalUnitBallLMO`, `measurable_canonicalUnitBallLMO`). | Algorithms 1–2 (`eq:update_rule_stoch`, `eq:update_rule`), Section 3.1 (`eq:b9f8dgfd`), Appendix B.1 (`sec:step_note`). |
| [`Defs.lean`](Papers/arxiv_2505_13416/Defs.lean) | Problem setup (`eq:problem`, `layerGrad`, `initSuboptimality`), Assumptions 1–4 (`IsLayerwiseL0L1Smooth`, `IsUnbiasedBoundedVar`, `IsLayerwisePL`, `IsUnbiasedBoundedRelVar`), bridges to `TauCeti.IsPolyakLojasiewicz` and `Optimization.IsContractiveCompressor`, Algorithms 1–2 (`IsDetGluonTrajectory`, `IsStochGluonTrajectory`, `stochGluonIter`), and `blockSigma` independence/Fubini lemmas. | Lines 91–126, 189–195, 327–332, 595–616, 821–829, 913–932. |
| [`AuxiliaryLemmas.lean`](Papers/arxiv_2505_13416/AuxiliaryLemmas.lean) | Taylor remainder & quadratic descent (`abs_sub_sub_inner_gradient_le`, `abs_apply_le`), Lemma 2 (`IsMaxNormSmooth`, `bilinearCounterexample`, `exists_isMaxNormSmooth_not_isLayerwiseL0L1Smooth`, and three adjusted formulations), weighted Cauchy–Schwarz (`sq_sum_mul_div_sum_mul_sq_le`), step-decay product-sum bound (`sum_rpow_neg_mul_prod_one_sub_le`), and momentum series bounds (`tech2_part1`, `tech2_part2`, `sum_rpow_neg_three_halves_le_three`). | Appendix A (Lemmas 1–5) and line 1244 (`I_4`). |
| [`Examples.lean`](Papers/arxiv_2505_13416/Examples.lean) | Matrix `spectralSeminorm` ↔ `Matrix.nuclearNorm` and `l1ToLinftySeminorm` ↔ entrywise $\ell_1$, Normalized GD, SignGD (`matrixSign`), Muon (`isLinearMinOracle_muon`), `unScion` for LLMs (`unScionLLMUnitBallLMO`, `isLinearMinOracle_unScionLLM_step`), and `unScion` for CNNs (`conv4DToMatrix`, `unScionBiasSeminorm`, `unScionConvSeminorm`, `isLinearMinOracle_unScionConv`, `isLinearMinOracle_unScionCNNHead`). | Section 3.1 (`sec:det_examples`, `eq:scion_llm_main`) and Appendix C.1 (`sec:lmo_examples`, `eq:muon`, `eq:scion_llm`, `eq:scion_cnn`). |
| [`Deterministic.lean`](Papers/arxiv_2505_13416/Deterministic.lean) | Per-step descent & telescoping (`detGluon_step_descent`, `detGluon_telescoping`), Theorem 3 & Theorem 1 (`detGluon_convergence_full_part1`, `detGluon_convergence_full_part2`, `detGluon_convergence`, `detGluonIter_convergence`), Remark 4 (`inv_harmonicMeanInv_le_sup'`, `remDet_chebyshev_counterexample`, adjusted formulations), Theorem 5 under layer-wise PŁ (`detGluon_pl_convergence_part1`, `detGluon_pl_convergence_part2`), and joint `unScion` non-vacuity (`unScionWitness_joint`). | Theorem 1 (`theorem:1`), Appendix C.2 (`theorem:1_full`, `rem:det`), Appendix C.3 (`theorem:1-pl`). |
| [`StochasticAdaptive.lean`](Papers/arxiv_2505_13416/StochasticAdaptive.lean) | Almost-sure descent & telescoping (`stochAdaptive_step_descent_ae`, `stochAdaptive_telescoping`), Theorem 7 Part 1 (`stochAdaptive_convergence_part1`), expectation-restored & pathwise `a.s.` repairs of Part 2 (`stochAdaptive_convergence_part2_repaired`, `stochAdaptive_convergence_part2_ae_repaired`), and joint `unScion` non-vacuity (`stochAdaptive_joint_nonvacuity`). | Appendix D.1 (`theorem:2`). |
| [`StochasticAdaptiveCounterexample.lean`](Papers/arxiv_2505_13416/StochasticAdaptiveCounterexample.lean) | Smooth ($C^\infty$) convex single-layer counterexample (`l1Seminorm2`, `ceObjective`, `ceStochGrad`, `ceSampleMeasure`, `forall_traj_stochAdaptive_part2_counterexample`, `stochAdaptive_part2_counterexample`) refuting the unaveraged Part 2 inequality of Theorem 7 pointwise and `P`-almost surely. | Appendix D.1 (`theorem:2`, lines 949–958 & 1092). |
| [`StochasticMomentum.lean`](Papers/arxiv_2505_13416/StochasticMomentum.lean) | Momentum error decomposition (`momentum_err_decomp`), telescoping (`stochMomentum_telescoping`), martingale orthogonality (`integral_inner_gradNoise_eq_zero`), norm-equivalence noise bound (`integral_dualNorm_sum_gradNoise_le`), sharp general-norm Theorem 8 & Theorem 2 bounds (`stochMomentum_convergence_part1_equivRatio`, `stochMomentum_convergence_part2_equivRatio`, `stochMomentum_main_rate_equivRatio`), exact Euclidean specializations (`stochMomentum_convergence_part1_euclidean`, `stochMomentum_convergence_part2_euclidean`, `stochMomentum_main_rate_euclidean`), and joint `unScion` non-vacuity (`stochMomentum_unScion_nonvacuity`). | Section 3.2 (`theorem:3`, `eq:stoch_rate`) and Appendix D.2 (`theorem:3_appendix`). |
| [`StochasticMomentumCounterexample.lean`](Papers/arxiv_2505_13416/StochasticMomentumCounterexample.lean) | Two-step $\ell_\infty / \ell_1$ martingale counterexample (`errata_martingale_l1_counterexample`) and full non-Euclidean $O(K^2)$-dimensional counterexamples (`errata_theorem8_part1_counterexample`, `errata_theorem8_part2_counterexample`) refuting the dimension-free noise claims in proof lines 1190–1196 and Theorem 8 Parts 1–2. | Appendix D.2 (`theorem:3_appendix`, lines 1108–1123 & 1190–1196). |

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_13416
lake exe axioms --module Papers.arxiv_2505_13416
```
