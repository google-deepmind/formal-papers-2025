# Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise (`arXiv:2508.15523v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise*
- **Author(s)**: Salman Habib, Remi Chou, Taejoon Kim
- **Copyright**: Copyright © 2025 Salman Habib, Remi Chou, Taejoon Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.15523 (`arXiv:2508.15523v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This repository entry formalizes `arXiv:2508.15523v1` (pinned latest non-withdrawn version; `main.tex`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Partial formalization due to a refuted key claim**: Every sound definition, construction, Taylor analysis, noiseless and stabilized differential-privacy guarantee, noisy-input derivation (for data-independent scale parameters), DP-SGD sensitivity and privacy theorem, Appendix G perturbation complexity calculation, and Appendix H sensitivity optimization result is formalized in `Papers/arxiv_2508_15523/`. Key Proposition 4 (`main.tex:418–421`) and `main.tex:414` are formally disproved, and the strictly dependent downstream remarks and comparisons are omitted rather than proved conditionally.
- **Localized discrepancies and repairs**: Nine algebraic, sign, remainder, and data-dependent noise-scale discrepancies in the preprint are documented with formal Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).
- **Empirical / prose sections**: Section VII (`main.tex:487–534`) evaluates the WBAN Fitbit experiment empirically (its benchmark configuration $m = 2, n = 14, l = 7, C = 4, c_{j,i} = 2.5, \sigma = 5$ is used in the joint non-vacuity and perturbation-complexity theorems), and Section VIII (`main.tex:536–537`) is a prose conclusion with no additional mathematical claims.

---

## Module Architecture

| Module | Sections / Appendices | Summary of Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2508_15523.lean`](Papers/arxiv_2508_15523/) | — | Umbrella module re-exporting all six formalization modules |
| [`Defs.lean`](Papers/arxiv_2508_15523/Defs.lean) | §§II–III (`main.tex:135–231`) | Normalized datasets, Hamming adjacency (`InformationTheory.HammingDistOne`), PDF-ratio & measure-theoretic $\varepsilon$-DP (`InformationTheory.IsDifferentiallyPrivate`), $\ell_1$-sensitivity, product Laplace mechanism, standard & distributed autoencoder losses, WBAN non-vacuity (`da_architecture_nonvacuous`) |
| [`TaylorAndNoiselessSPOF.lean`](Papers/arxiv_2508_15523/TaylorAndNoiselessSPOF.lean) | §IV, Alg. 1 Step 5, Apps. A, B.I, C.I (`main.tex:233–331, 350–358, 378, 545–616, 686–701`) | Loss derivatives, `ContDiff ℝ ω` smoothness, exact 2nd-order Taylor expansion, Errata 1–3 (`erratum_quadratic_half_dropped`, `no_uniform_deriv_bound_logOnePlusExp`, `alg1_sqrt2_factor_fails_isDifferentiallyPrivate`), repaired Lagrange bound $\delta^3 / (36\sqrt{3})$, Proposition 2 (`prop_spof_isDifferentiallyPrivate`) |
| [`LossStabilization.lean`](Papers/arxiv_2508_15523/LossStabilization.lean) | §V, App. D (`main.tex:334–392, 719–761`) | Stabilized logits, true polynomial shift (`lossStabTrueShiftedSum_eq`), Proposition 3 & fixed-scalar $\varepsilon$-DP (`prop_lossStab_isDifferentiallyPrivate`, `lossStabTrueQuery_isDifferentiallyPrivate`), negative-$c$ and data-dependent-$c(\mathbf{x}_j)$ errata |
| [`NoisyInputsLoss.lean`](Papers/arxiv_2508_15523/NoisyInputsLoss.lean) | §V (Thm. 1), Apps. C.II, E (`main.tex:395–412, 704–717, 764–860`) | Noisy hidden scaling $b_{j,r}$ & logit decomposition $\hat{z}_{j,i} = b_j z_{j,i} - t_{j,i}$, affine Taylor chain rule ($b_j^2 / 8$ at $a = 0$), Theorem 1 $b_j^2$ erratum, fixed-scale Appendix C.II DP vs. data-dependent $b_j(\mathcal{D})$ & $b_j^2$ refutations |
| [`NoisyPrivacyRefutation.lean`](Papers/arxiv_2508_15523/NoisyPrivacyRefutation.lean) | §V (Prop. 4), App. F (`main.tex:414, 418–421, 863–1062`) | Appendix F.I sensitivity difference, Gaussian linear-combination law & log-normal PDF, corrected rational inverse & Jacobian, max-order-statistics CDF, unconditional disproofs of Proposition 4 & joint WBAN non-vacuity |
| [`DPSGDAndComplexity.lean`](Papers/arxiv_2508_15523/DPSGDAndComplexity.lean) | §VI, Apps. B.II, G, H (`main.tex:429–484, 523, 618–680, 1094–1295`) | Unclipped & $\ell_2$-clipped DA gradients, noiseless & noisy DP-SGD $\ell_1$-sensitivity bounds and $\varepsilon$-DP, AMD K7 perturbation complexities ($C_{\mathrm{SPOF}} = (19+l)n$, $C_{\mathrm{DP-SGD}} = 80n + 283$, $> 74\%$ WBAN reduction), Appendix H bounds & errata |

## Formalization Notes

This note documents mathematical discrepancies observed while formalizing Salman Habib, Rémi A. Chou, and Taejoon Kim, *Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise*, `arXiv:2508.15523v1` (`main.tex`). All counterexamples, repairs, and disproofs below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 4 (`main.tex:418–421`) and `main.tex:414`

**Source statement**: At `main.tex:414`, the text asserts $\Pr[b_{\max} < 1] \ge 0.5$ for sufficiently large environmental noise standard deviation $\sigma$. Proposition 4 (`main.tex:418–421`) concludes that $\Pr[b_j < 1] \ge 0.5$ and $\Pr[\hat{\Delta}_{\mathrm{SPOF}}^{[N]} < \hat{\Delta}_{\mathrm{SPOF}}] = \Pr[b_j < 1] \ge 0.5$. (Note that Figure 4, `pics/prob.pdf`, plots the Monte Carlo trapezoidal integral of $F_{b_{\max}}(1)$ approaching $0.5$ strictly from below.)

**Discrepancy**: Because $h_{j,r} = \sigma((\mathbf{W}_j^\top \mathbf{x}_j)_r) \in (0, 1)$, the coordinate scaling factor
$$b_{j,r} = \frac{e^{d_r}}{1 + (e^{d_r} - 1) h_{j,r}} > 0, \qquad d_r = (\mathbf{W}_j^\top \mathbf{n}_j)_r,$$
satisfies $b_{j,r} \ge 1$ whenever $d_r \ge 0$ and $b_{j,r} > 1/2$ whenever $d_r > -\ln 2$. Consequently, for every latent dimension $l \ge 2$:
1. Whenever $\mathbf{W}_{j(:,0)} = \mathbf{0}$, $b_{j,0} = 1$ identically, so $b_j = \sum_{r=1}^l b_{j,r} > 1$ everywhere and $\Pr[b_j < 1] = 0$.
2. Whenever $\mathbf{W}_{j(:,0)} \neq \mathbf{0}$, the event $\{b_j < 1\}$ is contained in the half-space $\{d_0 < 0\}$ (of Gaussian probability $1/2$) and is disjoint from the nonempty open set $\{-\ln 2 < d_0 < 0,\ -\ln 2 < d_1\}$ (where $b_{j,0} + b_{j,1} > 1$), which has strictly positive measure under $\mathbf{n}_j \sim \mathcal{N}(0, \sigma^2 I_n)$ for every $\sigma > 0$.

Hence $\Pr[b_j < 1] < 1/2$ and $\Pr[\hat{\Delta}_{\mathrm{SPOF}}^{[N]} < \hat{\Delta}_{\mathrm{SPOF}}] < 1/2$ for **all** $l \ge 2$, **all** $\sigma > 0$, **all** encoder weight matrices $\mathbf{W}_j \in \mathbb{R}^{n \times l}$, and **all** inputs $\mathbf{x}_j \in [0, 1]^n$. Likewise, under the Appendix F.II i.i.d. model $b_{\max} = l \max_{1 \le s \le N} X_s$ with positive Gaussian variance $v > 0$, $\Pr[b_{\max} < 1] = \Pr[X_1 < 1/l]^N < 1/2$ for all $l \ge 1, N \ge 1$ satisfying $l \ge 2$ or $N \ge 2$ (and in fact $\Pr[b_j < 1] \le 2^{-l}$ under i.i.d. coordinates $d_r$).

**Lean disproofs (`Papers/arxiv_2508_15523/NoisyPrivacyRefutation.lean`)**:
- `Papers.arxiv_2508_15523.disproof_prop_prob_b_j_lt_one` (generalized by `Papers.arxiv_2508_15523.disproof_prop_prob_b_j_lt_one_of_mem`)
- `Papers.arxiv_2508_15523.disproof_prop_prob_b_max_lt_one`
- `Papers.arxiv_2508_15523.disproof_prop_prob_hatDelta_lt` (and `Papers.arxiv_2508_15523.disproof_prop_prob_hatDelta_lt_of_mem`)
- `Papers.arxiv_2508_15523.disproof_prop_prob_iid_b_j_lt_one`
- `Papers.arxiv_2508_15523.not_exists_large_sigma_prop_prob`
- `Papers.arxiv_2508_15523.not_prop_prob_b_max_ge_half`
- `Papers.arxiv_2508_15523.standing_hypotheses_nonvacuous` (joint witness on the paper's WBAN dimensions $n = 14, l = 7, m = 2, \sigma = 5, \varepsilon = 1, c_j = 5/2$)

Because this probability claim cannot be repaired under the paper's definitions, the strictly dependent downstream statements—Remark 1 (`main.tex:423–426`, claiming noisy-input SPOF achieves higher reconstruction accuracy than noiseless SPOF from $\Pr[\hat{\Delta}_{\mathrm{SPOF}}^{[N]} < \hat{\Delta}_{\mathrm{SPOF}}] \ge 0.5$), Remark 2 (`main.tex:1064–1067`, inferring from `pics/prob.pdf` that noisy-input SPOF requires less DP noise with probability at least $0.5$), and the Section VI probability comparisons (`main.tex:460`, claiming $\Pr[b_j < 1] \ge 0.5$ yields $\Pr[\Delta_{\mathrm{SGD}}^{[N]} < \Delta_{\mathrm{SGD}}] \ge 0.5$ when $\|\nabla \hat{L}_j\|_2 < C$ and unconditionally for $\bar{\Delta}_{\mathrm{SPOF}}^{[N]} < \bar{\Delta}_{\mathrm{SPOF}}$)—are omitted from the formalization.

---

### 2. Sign Error and Missing $1/2$ Factor in Second-Order Taylor Expansion (`main.tex:266, 283–284, 307, 314, 318`)

**Source statement**: At `main.tex:266`, the second derivative of $f_{j,i,2}(z) = (1 - x_{j,i}) \log(1 + e^z)$ is printed as $-(1 - x_{j,i}) \frac{e^{-a}}{(1 + e^{-a})^2}$. Furthermore, in `main.tex:283–284`, `main.tex:307`, and `main.tex:314, 318`, the quadratic term drops the $1/2$ factor from (8) (`main.tex:240`), yielding $\alpha_{j,i,3} = 0.5 x_{j,i} - 0.25$ at $a = 0$.

**Discrepancy and repair**: Since $f_{j,i,2}'(z) = \frac{1 - x_{j,i}}{1 + e^{-z}}$, differentiating gives $f_{j,i,2}''(a) = +\frac{(1 - x_{j,i}) e^{-a}}{(1 + e^{-a})^2}$. With the positive sign and the $1/2$ Taylor factor restored, $f_{j,i,1}(z) + f_{j,i,2}(z) = -x_{j,i} z + \log(1 + e^z)$ has second derivative $\sigma(a)(1 - \sigma(a)) = (2 + e^a + e^{-a})^{-1}$, independent of $x_{j,i}$; hence the true second-order Taylor quadratic coefficient at $a = 0$ is $1/8$, not $0.5 x_{j,i} - 0.25$. Proposition 2 remains valid as a statement about the explicitly defined query $\sum_{p=2}^3 \alpha_{j,i,p}$.

**Lean theorems (`Papers/arxiv_2508_15523/TaylorAndNoiselessSPOF.lean`)**:
- `Papers.arxiv_2508_15523.erratum_lossTerm₂_second_deriv_sign`
- `Papers.arxiv_2508_15523.taylorWithinEval_lossSum_two` and `taylorWithinEval_lossSum_two_zero`
- `Papers.arxiv_2508_15523.erratum_quadratic_half_dropped`
- `Papers.arxiv_2508_15523.erratum_spofApproxLossZero_ne_daUserLossTaylor2`

---

### 3. Uninhabitable Uniform Higher-Derivative Bound in Proposition 1 / Appendix A (`main.tex:289–296, 557, 571`)

**Source statement**: Appendix A (`main.tex:571`) derives Proposition 1 (eq. (10), `main.tex:292`) by assuming a uniform constant $G > 0$ such that $|f_{j,i,k}^{(r)}(a)| \le G$ for all $r \ge 3$ at a fixed expansion point $a \in \mathbb{R}$, and defines $E_j$ at `main.tex:557` as the $1/n$-averaged error rather than the unnormalized sum in `main.tex:224`.

**Discrepancy and repair**: Because $z \mapsto \log(1 + e^z)$ has complex poles/logarithmic branch points at $z = \pm i \pi$ (finite radius of convergence around every $a \in \mathbb{R}$), its higher derivatives $f_{j,i,k}^{(r)}(a)$ cannot satisfy $|f_{j,i,k}^{(r)}(a)| \le G$ for all $r \ge 3$ at any $a \in \mathbb{R}$ or $x_{j,i} \in [0, 1]$ (if such a $G$ existed, the Taylor series would represent an entire function extending $1 + e^z = e^{F(z)}$ to $z = i\pi$, contradicting $e^{F(i\pi)} \neq 0$). Replacing this hypothesis by Lagrange's remainder theorem together with the global bound $|\sigma'''(\xi)| \le \frac{1}{6\sqrt{3}}$ yields the sharp unconditional remainder bound $|E_j| \le \frac{\delta^3}{36\sqrt{3}}$ for $|z_{j,i} - a| \le \delta$, which converges to $0$ as $\delta \to 0^+$.

**Lean theorems (`Papers/arxiv_2508_15523/TaylorAndNoiselessSPOF.lean`)**:
- `Papers.arxiv_2508_15523.no_uniform_deriv_bound_logOnePlusExp`
- `Papers.arxiv_2508_15523.erratum_appendixA_uniform_deriv_bound_vacuous`
- `Papers.arxiv_2508_15523.taylorRemainder_series_bound` (verified conditional form)
- `Papers.arxiv_2508_15523.abs_sub_taylorWithinEval_lossSum_le` and `abs_daUserLoss_sub_taylor2_div_n_le` (sharp $\delta^3 / (36\sqrt{3})$ repair)

---

### 4. Algorithm 1 Step 5 $\sqrt{2}$ Laplace-Scale Divisor (`main.tex:350–358, 378`)

**Source statement**: Algorithm 1 Step 5 (`main.tex:350–358, 378`) perturbs each of the $2n$ coefficients $\alpha_{j,i,2}$ and $\alpha_{j,i,3}$ ($i \in \{1, \ldots, n\}$) independently with $\mathrm{Lap}(\hat{\Delta}_{\mathrm{SPOF}} / (\sqrt{2}\varepsilon))$, reasoning from variance matching ($2 \cdot (\hat{\Delta}/(\sqrt{2}\varepsilon))^2 = (\hat{\Delta}/\varepsilon)^2$) rather than $\ell_1$-sensitivity / Laplace scale composition.

**Discrepancy and repair**: When $c_j = 0$ and the adversary observes the $2n$ perturbed coefficients $(\alpha_{j,i,2} + M_{i,1}, \alpha_{j,i,3} + M_{i,2})_{i=1}^n$ with i.i.d. scale $\bar{\Delta}_{\mathrm{SPOF}} / (\sqrt{2}\varepsilon)$, the $\ell_1$-sensitivity of the $2n$-vector equals $n + n/2 = \bar{\Delta}_{\mathrm{SPOF}}$ at adjacent datasets $\mathbf{x}_j = \mathbf{0}$ and $\mathbf{x}_j' = \mathbf{1}$. Hence the joint PDF ratio reaches $\exp(\sqrt{2}\varepsilon) > \exp(\varepsilon)$ for every $n \ge 1$ and $\varepsilon > 0$, violating both PDF-ratio and measure-theoretic $(\varepsilon, 0)$-DP. Differential privacy holds when perturbing the scalar sum $\alpha_{j,i,2} + \alpha_{j,i,3}$ with scale $\hat{\Delta}_{\mathrm{SPOF}} / \varepsilon$ (`prop_spof_isDifferentiallyPrivate`, `prop_lossStab_isDifferentiallyPrivate`) or perturbing both components with scale $\hat{\Delta}_{\mathrm{SPOF}} / \varepsilon$.

**Lean theorems (`Papers/arxiv_2508_15523/TaylorAndNoiselessSPOF.lean`)**:
- `Papers.arxiv_2508_15523.alg1_sqrt2_factor_pdf_ratio`
- `Papers.arxiv_2508_15523.alg1_sqrt2_factor_fails_dp`
- `Papers.arxiv_2508_15523.alg1_sqrt2_factor_fails_isDifferentiallyPrivate`

---

### 5. Loss Stabilization Shift Algebra, $c_j$ Sign, and Data-Dependent $c_j(\mathbf{x}_j)$ (`main.tex:338–341, 358, 729, 733–735, 757`)

**Source statement**:
1. Appendix D (`main.tex:733–734`) rewrites $\sum_{i=1}^n (\alpha_{j,i,2}(z_{j,i} + c_j) + \alpha_{j,i,3}(z_{j,i} + c_j)^2)$ as $c_j^2 \sum_i \alpha_{j,i,3} + \sum_i (\alpha_{j,i,2}(1 + 2c_j) z_{j,i} + \alpha_{j,i,3} z_{j,i}^2)$, and `main.tex:757` drops a factor of $2$ in $|\alpha_{j,i,2} c_j|$ compared to `main.tex:756`.
2. Proposition 3 (`main.tex:338–341`) defines $\hat{\Delta}_{\mathrm{SPOF}} = \bar{\Delta}_{\mathrm{SPOF}} + n c_j (c_j / 2 + 2)$ without restricting $c_j \ge 0$.
3. `main.tex:358, 729` defines the scalar shift $c_j = \mathbf{c}_j^\top \mathbf{h}_j$ as a function of the hidden vector $\mathbf{h}_j = \sigma(\mathbf{W}_j^\top \mathbf{x}_j)$, and uses $\hat{\Delta}_{\mathrm{SPOF}} / \varepsilon$ as the Laplace noise scale.

**Discrepancy and repair**:
1. The true shifted sum is $\sum_{i=1}^n ((\alpha_{j,i,2} c_j + \alpha_{j,i,3} c_j^2) + (\alpha_{j,i,2} + 2c_j \alpha_{j,i,3}) z_{j,i} + \alpha_{j,i,3} z_{j,i}^2)$, omitting both the linear constant term $\alpha_{j,i,2} c_j$ and misassigning $2 c_j \alpha_{j,i,3}$ to $2 c_j \alpha_{j,i,2}$ (`lossStabTrueShiftedSum_eq`).
2. When $c_j = -2$ (or any $c_j \in (-3, -1)$) and $n \ge 1$, $\hat{\Delta}_{\mathrm{SPOF}} = -n/2 < 0$, which cannot serve as a positive Laplace scale.
3. Because $\mathbf{h}_j(\mathbf{x}_j)$ depends on the private input $\mathbf{x}_j$, choosing $c_j(\mathcal{D}) = \mathbf{c}_j^\top \mathbf{h}_j(\mathbf{x}_j)$ makes the Laplace scale $\hat{\Delta}_{\mathrm{SPOF}}(c_j(\mathcal{D})) / \varepsilon$ dataset-dependent. Whenever two adjacent normalized datasets have distinct scales $0 < d' < d$, the PDF ratio diverges to $+\infty$ along $q_0 \to +\infty$ and $(\varepsilon, 0)$-DP fails for every $\varepsilon > 0$.
4. When $c_j \ge 0$ is fixed independently of $\mathcal{D}$ (as in `main.tex:525`, where $c_{j,i} = 2.5$ is chosen before training or on a fixed scalar), both the Appendix D query and the true shifted non-constant query satisfy $(\varepsilon, 0)$-DP.

**Lean theorems (`Papers/arxiv_2508_15523/LossStabilization.lean`)**:
- `Papers.arxiv_2508_15523.lossStabTrueShiftedSum_eq`, `erratum_lossStab_poly_identity_false`, `erratum_lossStab_poly_identity_daLogit_false`
- `Papers.arxiv_2508_15523.erratum_lossStab_negative_c`
- `Papers.arxiv_2508_15523.erratum_lossStab_data_dependent_c_fails_dp` and `erratum_lossStab_data_dependent_c_fails_isDifferentiallyPrivate`
- Repaired fixed-scalar DP theorems: `prop_lossStab_pdf_ratio`, `prop_lossStab_isDifferentiallyPrivate`, `lossStabTrueQuery_isDifferentiallyPrivate`, `lossStabTrueQuery_isDifferentiallyPrivate_tight`

---

### 6. Theorem 1 and Appendix E Quadratic Coefficient (`main.tex:403, 408, 849, 852, 856`)

**Source statement**: Theorem 1 (`main.tex:403, 408`) and Appendix E (`main.tex:849, 852, 856`) write $\tilde{L}_j^{[N]}$ with quadratic coefficient $\alpha_{j,i,3}^{[N]} = b_j \alpha_{j,i,3}$ and print $\tilde{f}_{j,i,2}^{(2)}(a)$ with a leading minus sign and factor $b_j$.

**Discrepancy and repair**: Under the affine substitution $\hat{z}_{j,i} = b_j z_{j,i} - t_{j,i}$, the chain rule (`main.tex:846`) gives $\tilde{f}_{j,i,k}^{(r)}(a) = b_j^r f_{j,i,k}^{(r)}(a)$, so the second-order derivative carries $b_j^2$ rather than $b_j$, and the true second-order Taylor polynomial of $L_j^{[N]}$ at $a = 0$ has quadratic coefficient $b_j^2 / 8$ (`true_noisy_taylor_coeffs_zero`). For $b_j \notin \{0, 1, 2\}$, `paperNoisyApproxLoss` disagrees with both the true second-order Taylor approximation and the $b_j^2$-scaled paper formula.

**Lean theorems (`Papers/arxiv_2508_15523/NoisyInputsLoss.lean`)**:
- `Papers.arxiv_2508_15523.iteratedDeriv_lossSum_comp_affine`, `true_noisy_taylor_coeffs`, `true_noisy_taylor_coeffs_zero`
- `Papers.arxiv_2508_15523.erratum_thm1_coeff_ne`, `erratum_thm1_quadratic_b_sq`

---

### 7. Appendix C.II Data-Dependent $b_j(\mathcal{D})$ Scale and $b_j^2$ Sensitivity (`main.tex:704–717`)

**Source statement**: Appendix C.II (`main.tex:707–716`) claims $\varepsilon$-DP when replacing $\bar{\Delta}_{\mathrm{SPOF}}$ by $\bar{\Delta}_{\mathrm{SPOF}}^{[N]} = b_j \bar{\Delta}_{\mathrm{SPOF}}$ and $\alpha_{j,i,p}$ by $\alpha_{j,i,p}^{[N]} = b_j \alpha_{j,i,p}$.

**Discrepancy and repair**:
1. By `main.tex:778, 799`, $b_j(\mathcal{D}) = \sum_{r=1}^l \frac{e^{d_r}}{1 + (e^{d_r} - 1) h_{j,r}(\mathbf{x}_j)}$ depends on the private input $\mathbf{x}_j$ whenever $\mathbf{n}_j \neq \mathbf{0}$. Conditioning the Laplace noise scale $b_j(\mathcal{D}) \bar{\Delta}_{\mathrm{SPOF}} / \varepsilon$ on $\mathcal{D}$ yields distinct noise scales across neighboring normalized datasets, causing the PDF ratio to be unbounded and violating both PDF-ratio and measure-theoretic $(\varepsilon, 0)$-DP for every $\varepsilon > 0$.
2. Even for a fixed data-independent constant $b_j > 5$, using the $b_j^2$-scaled quadratic coefficient $b_j^2 \alpha_{j,i,3}$ from `main.tex:846` produces an $\ell_1$-sensitivity strictly greater than $b_j \bar{\Delta}_{\mathrm{SPOF}}$, breaking $\varepsilon$-DP at scale $b_j \bar{\Delta}_{\mathrm{SPOF}} / \varepsilon$.
3. For a fixed data-independent constant $b > 0$ on the linear-in-$b$ query, $\varepsilon$-DP holds (`appCII_fixed_b_dp`).

**Lean theorems (`Papers/arxiv_2508_15523/NoisyInputsLoss.lean`)**:
- `Papers.arxiv_2508_15523.appCII_fixed_b_dp`
- `Papers.arxiv_2508_15523.appCII_data_dependent_b_fails_dp_of_scale_ne` and `erratum_appCII_data_dependent_b_fails_dp`
- `Papers.arxiv_2508_15523.erratum_appCII_b_sq_exceeds_scale`

---

### 8. Appendix F.II Variance Norm Square and Inverse / Jacobian Formulas (`main.tex:921, 932, 950, 954, 959, 970, 975–976, 988–989`)

**Source statement**:
1. At `main.tex:921, 932`, the variance of $\mathbf{W}_{j(i:)}^\top \mathbf{n}_j$ under $\mathbf{n}_j \sim \mathcal{N}(0, \sigma^2 I_n)$ is written as $\sigma^2 \|\mathbf{W}_{j(i:)}\|_2$.
2. At `main.tex:950, 954, 959, 970, 975–976, 988–989`, solving $X(y) = \frac{y}{1 + h(y - 1)} = x$ yields $y = \frac{x}{1 - hx + h}$ and $\frac{dy}{dx} = \frac{1 + h}{(1 - hx + h)^2}$.

**Discrepancy and repair**:
1. By bilinearity of variance across independent coordinates, $\mathrm{Var}(\mathbf{W}_{j(i:)}^\top \mathbf{n}_j) = \sigma^2 \sum_k W_{j,k,i}^2 = \sigma^2 \|\mathbf{W}_{j(i:)}\|_2^2$ (missing the norm square; e.g., $4 \neq 2$ when $\sigma = 1$ and $\mathbf{w} = (2)$).
2. Solving $x(1 + h(y - 1)) = y$ gives $y(1 - hx) = x(1 - h)$, so for $h \in [0, 1)$ the exact inverse is $y = \frac{x(1 - h)}{1 - hx}$ with derivative $\frac{dy}{dx} = \frac{1 - h}{(1 - hx)^2}$. At $h = 1/2, y = 2$ ($x = 4/3$), the paper's formula evaluates to $8/5 \neq 2$ with derivative $54/25 \neq 9/2$.

**Lean theorems (`Papers/arxiv_2508_15523/NoisyPrivacyRefutation.lean`)**:
- `Papers.arxiv_2508_15523.variance_dotProduct_gaussianNoiseMeasure`, `erratum_dotProduct_variance_norm_false`
- `Papers.arxiv_2508_15523.noisyHiddenScaleInv_left_inv`, `noisyHiddenScaleInv_right_inv`, `hasDerivAt_noisyHiddenScaleInv`
- `Papers.arxiv_2508_15523.erratum_inverse_formula_false`, `erratum_inverse_deriv_false`

---

### 9. Appendix H Coordinate Sensitivity Simplification and Negative-$a$ Bound (`main.tex:1159–1160, 1233`)

**Source statement**:
1. At `main.tex:1159–1160`, the SPOF coordinate sensitivity upper bound is simplified from `main.tex:1157` to $\Delta_{\mathrm{SPOF}}(i) = \log(1 + e^a) + 2\left(\frac{\log(1+e^{-a})}{\log(1+e^a)} + \frac{2e^a}{(1+e^a)^2} + \frac{e^a}{1+e^a}\right)$.
2. At `main.tex:1233`, the unclipped DP-SGD coordinate bound is evaluated as $\Delta_{\mathrm{SGD}(1)}(i) = 2\max_{x_{j,i} \in [0, 1]} \left|\frac{e^a}{1+e^a} - x_{j,i}\right| = \frac{2e^a}{1+e^a}$.

**Discrepancy and repair**:
1. At $a = 0$, the exact supremum of `main.tex:1157` equals $2\log 2 + \frac{3}{2}$, whereas the simplified expression in `main.tex:1160` evaluates to $\log 2 + 4$.
2. Over $x_{j,i} \in [0, 1]$, the exact supremum is $2 \max\!\left(\frac{e^a}{1 + e^a}, \frac{1}{1 + e^a}\right) \ge 1$; `main.tex:1233` holds for $a \ge 0$, but for every $a < 0$ the maximum is attained at $x_{j,i} = 1$ with value $\frac{2}{1 + e^a} > \frac{2e^a}{1 + e^a}$.

**Lean theorems (`Papers/arxiv_2508_15523/DPSGDAndComplexity.lean`)**:
- `Papers.arxiv_2508_15523.spof_coord_sensitivity_bound`, `spof_coord_sensitivity_bound_zero`, `erratum_appH_spof_formula`
- `Papers.arxiv_2508_15523.dpsgd_coord_unclipped_exact`, `erratum_appH_dpsgd_neg_a_of_neg`, `erratum_appH_dpsgd_neg_a`
