# Formalization of *A Risk-Sensitive Ergodic Singular Stochastic Control Problem* (`arXiv:2509.09835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*
- **Author(s)**: Justin Gwee, Mihail Zervos
- **Copyright**: Copyright © 2025 Justin Gwee, Mihail Zervos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09835v1 (`arXiv:2509.09835v1`); DOI: https://doi.org/10.1137/24m166557x; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, examples, main existence/verification theorems, and comparative statics in Sections 1–4 of `GweeZervos.tex` (`arXiv:2509.09835v1`, 1,755 compiled lines) are formalized inside `namespace Papers.arxiv_2509_09835` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms, zero megatheorems, and zero unproved conjecture hypotheses.

Five mathematical statements or auxiliary proof steps in the source preprint do not hold in general under the standing assumptions (`Assumption1` and `Assumption2`): the spurious normalizing constant in Example 1 (L316), the sign typo in Example 2 (L450), the auxiliary identities $H_+(\beta_+) = 0$ and $\Gamma(\beta_+) = \alpha_-$ in Section 4's proof of Theorem 3(I) (L1117, L1165, L1172–1173), the claim $\lim_{\theta \downarrow 0} \lambda_\star'(\theta) = \infty$ in Lemma 5(I) (L1488–1489), and the derivative signs $\alpha_\star'(\theta) < 0$, $\beta_\star'(\theta) > 0$ in Lemma 5(II) (L1493–1501). All five are documented with compiling genuine-carrier counterexamples and repaired statements in [Formalization Notes](#formalization-notes). All core results (Examples 1–3, Remark 1, Lemmas 1–2, Theorems 3(I)–(II), Theorem 4, and the corrected Lemma 5) are formally proved, together with non-vacuity witnesses on `ProbabilityTheory.SingleWienerSpace`.

## Module Map

| File | Mathematical Contents |
| :--- | :--- |
| [`Formulation.lean`](Papers/arxiv_2509_09835/Formulation.lean) | Assumptions 1–2, Definition 1 (`IsAdmissibleControl`), controlled SDE (`IsControlledState`), singular costs, `performanceIndex`, variational HJB (`IsHJBSolution`) |
| [`Examples.lean`](Papers/arxiv_2509_09835/Examples.lean) | Examples 1–3, Remark 1, `SingleWienerSpace` witnesses, Example 1 & 2 counterexamples/repairs |
| [`SturmLiouville.lean`](Papers/arxiv_2509_09835/SturmLiouville.lean) | Scale density, Sturm–Liouville reduction, normalized principal eigenpair, Riccati transform, Lemma 1 (`slEigenvalue_contDiffOn`, partial derivatives) |
| [`HJBExistence.lean`](Papers/arxiv_2509_09835/HJBExistence.lean) | Theorem 3(I) (`existsUnique_hjbFixedPointPair`, `alphaStar`, `betaStar`, `lambdaStar`) and Section 4 auxiliary-step counterexamples |
| [`HJBSolution.lean`](Papers/arxiv_2509_09835/HJBSolution.lean) | Theorem 3(II) (`optimalValue`, `contDiff_two_optimalValue`, `isHJBSolution_optimalValue`), uniqueness up to constant, Rayleigh lower bound |
| [`ReflectedPerformance.lean`](Papers/arxiv_2509_09835/ReflectedPerformance.lean) | Itô–Tanaka total-cost identities (`itoTanaka_totalCost_indist`, `itoTanaka_totalCost_contDiff_lt_indist`), reflected control `reflectedControl`, Lemma 2 |
| [`Verification.lean`](Papers/arxiv_2509_09835/Verification.lean) | Optimal control `optimalControlStar`, global verification lower bound, Theorem 4 (`verification_main_theorem`), `SingleWienerSpace` witness |
| [`ComparativeStatics.lean`](Papers/arxiv_2509_09835/ComparativeStatics.lean) | Continuity of $(\alpha_\star, \beta_\star, \lambda_\star)$, Lemma 5(I)–(II), uniform derivative bounds, reversed monotonicity/signs, and Lemma 5 counterexamples |

### Reusable `PaperLib` Foundations

Paper-independent analytic and probabilistic prerequisites are built on `Mathlib` and `TauCeti` in:
- `PaperLib/Topology/ConstrainedRoughPaths/TwoBarrierSkorokhod.lean`
- `PaperLib/Analysis/ODE/RobinSturmLiouville/{Eigenpair,PruferShooting,PrincipalEigenpair,ParameterContinuity,BoundaryDerivative}.lean`
- `PaperLib/Probability/StochasticCalculus/{CagladVariation,CagladTwoRegulator}.lean`
- `PaperLib/Probability/StochasticCalculus/ItoFormula/{CagladBackward,Caglad,CagladTanaka}.lean`
- `PaperLib/Probability/Diffusion/{PathwiseReflectedSDE,TwoBarrierSDE,TwoBarrierExistence,TwoBarrierControl}.lean`

## Paper-to-Lean Index

| Paper Item (`GweeZervos.tex`) | Primary Lean Declaration(s) in `Papers.arxiv_2509_09835` |
| :--- | :--- |
| Assumption 1 (L262–270) | `Assumption1` |
| Definition 1 (L277–288) | `IsControlledState`, `IsAdmissibleControl`, `admissibleState` |
| Example 1 (L291–326) | `hasLaw_ou`, `mgf_ou_sub_mean_eq`, `mgf_abs_ou_le`, `isAdmissibleControl_ou_zero` |
| Remark 1 (L328–336) | `not_isAdmissibleControl_bm_zero`, `singleWiener_not_isAdmissibleControl_bm_zero` |
| Assumption 2 (L361–410) | `HMinus`, `HPlus`, `IsHMinusSplit`, `IsHPlusSplit`, `Assumption2`, `alphaMinus`, `alphaPlus`, `betaMinus`, `betaPlus` |
| Example 2 (L416–457) | `assumption1_and_assumption2_ex2`, `alphaMinus_ex2_of_*`, `betaPlus_ex2_of_*` |
| Example 3 (L460–472) | `assumption1_and_assumption2_ex3`, `alpha_beta_ex3` |
| HJB equation (Section 3, L488–496) | `IsHJBSolution` |
| Lemma 1 (L672–695) | `slEigenvalue_contDiffOn`, `hasDerivAt_slEigenvalue_left`, `hasDerivAt_slEigenvalue_right`, `hasDerivAt_slEigenvalue_theta`, `slEigenvalue_theta_deriv_pos` |
| Lemma 2 (L853–870) | `reflectedControl`, `isAdmissibleControl_reflectedControl`, `performanceIndex_reflectedControl_eq` |
| Theorem 3(I) (L1055–1081) | `existsUnique_hjbFixedPointPair`, `alphaStar`, `betaStar`, `lambdaStar` |
| Theorem 3(II) (L1084–1100) | `optimalValueDeriv`, `optimalValue`, `contDiff_two_optimalValue`, `isHJBSolution_optimalValue`, `optimalValue_unique_up_to_const` |
| Theorem 4 (L1372–1390) | `optimalControlStar`, `optimalControlStar_properties`, `lambdaStar_le_performanceIndex`, `verification_main_theorem`, `example3_verification_witness` |
| Lemma 5(I)–(II) (L1477–1502) | `hasDerivAt_lambdaStar`, `deriv_lambdaStar_pos`, `strictMonoOn_lambdaStar`, `deriv_lambdaStar_lt_bound`, `deriv_lambdaStar_lt_const_bound`, `strictMonoOn_alphaStar_of_const`, `strictAntiOn_betaStar_of_const`, `deriv_alphaStar_pos_of_const`, `deriv_betaStar_neg_of_const` |

## Verification

Build the package and inspect axiom usage under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe axioms --module Papers.arxiv_2509_09835.Verification
lake exe axioms --module Papers.arxiv_2509_09835.ComparativeStatics
```

## Formalization Notes

### Statement Discrepancies and Proof-Step Notes (`arXiv:2509.09835v1`)

Source reference: Justin Gwee and Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*, `arXiv:2509.09835v1` (`GweeZervos.tex`, 1,755 compiled lines; DOI `10.1137/24m166557x`).

Each item below documents a mathematical statement or intermediate step in the compiled preprint that does not hold as written under its standing hypotheses, together with a compiling Lean 4 counterexample on genuine carriers satisfying all standing assumptions and the repaired statement proved under standard Lean axioms.

---

### 1. Spurious Normalization Factor in Example 1 (`GweeZervos.tex:316, 319`)

- **Compiled statement**: In Example 1, line 316 writes
  $$2 e^{p|m_T|}\mathbb{E}\bigl[e^{p(\overline{X}_T - m_T)}\bigr] = \frac{2}{\sqrt{2\pi \Sigma_T^2}} \exp\biggl(p|m_T| + \frac{1}{2}p^2 \Sigma_T^2\biggr),$$
  carrying the extra factor $1/\sqrt{2\pi \Sigma_T^2}$ into the asymptotic expression $\sqrt{\frac{4\gamma}{\pi \sigma^2}}\exp\bigl(p|\mu| + \frac{p^2\sigma^2}{4\gamma}\bigr)$ at line 319.
- **Discrepancy**: For a normal random variable $\overline{X}_T \sim \mathcal{N}(m_T, \Sigma_T^2)$, the centered moment-generating function is $\mathbb{E}[e^{p(\overline{X}_T - m_T)}] = \exp\bigl(\frac{1}{2}p^2\Sigma_T^2\bigr)$ with unit prefactor, so the true identity is $2 \exp\bigl(p|m_T| + \frac{1}{2}p^2\Sigma_T^2\bigr)$.
- **Formal counterexample**: `Papers.arxiv_2509_09835.not_mgf_eq_paper_ou_formula` in [`Examples.lean`](Papers/arxiv_2509_09835/Examples.lean) proves the strict inequality for $\gamma = 1$, $\mu = 0$, $\sigma_0 = 4$, $x = 0$, $T = 1$, and arbitrary $p \in \mathbb{R}$ on any filtered Brownian space.
- **Repaired result**: `mgf_ou_sub_mean_eq`, `mgf_abs_ou_le`, and `isAdmissibleControl_ou_zero` (plus `singleWiener_isAdmissibleControl_ou_zero`) establish the exact MGF bound and confirm that Example 1's admissibility conclusion $\xi = 0 \in \mathcal{A}$ holds unconditionally for all $\gamma > 0$.

---

### 2. Sign Typo in Negative-Discriminant $\beta_\pm(\theta)$ in Example 2 (`GweeZervos.tex:450`)

- **Compiled statement**: In Example 2, when $\frac{1}{2}\theta\sigma^2 K^2 - \frac{1}{4c}\gamma^2 K^2 + \gamma\mu K < 0$, line 450 states
  $$\beta_\pm(\theta) = -\frac{\gamma K}{2c} \pm \sqrt{-\frac{1}{c}\biggl(\frac{1}{2}\theta\sigma^2 K^2 - \frac{1}{4c}\gamma^2 K^2 + \gamma\mu K\biggr)}.$$
- **Discrepancy**: Completing the square in $H_+(x, \theta) = c\bigl(x - \frac{\gamma K}{2c}\bigr)^2 + \frac{1}{2}\theta\sigma^2 K^2 - \frac{1}{4c}\gamma^2 K^2 + \gamma\mu K$ (line 430) centers the parabola at $+\frac{\gamma K}{2c}$ rather than $-\frac{\gamma K}{2c}$ (as reflected at line 448 in the nonnegative-discriminant case).
- **Formal counterexamples**:
  - `Papers.arxiv_2509_09835.ex2_beta_sign_typo_ne` in [`Examples.lean`](Papers/arxiv_2509_09835/Examples.lean) shows that for every $\gamma, c, K > 0$ with negative discriminant, the true splitting thresholds `betaMinus` and `betaPlus` differ from the expressions with $-\frac{\gamma K}{2c}$.
  - `Papers.arxiv_2509_09835.ex2_beta_sign_typo_counterexample` constructs an explicit counterexample ($\gamma = 2, \sigma_0 = 1, \mu = 0, c = 1, K = 1, \theta = 1$, discriminant $-1/2 < 0$) where the candidate pair $b_\pm = -1 \pm \sqrt{1/2}$ fails `IsHPlusSplit` because $1 > b_+$ yet $H_+(1, 1) = -1/2 < 0$.
- **Repaired result**: `betaMinus_ex2_of_neg` and `betaPlus_ex2_of_neg` establish the exact formulas with vertex $+\frac{\gamma K}{2c}$ and verify `Assumption2` in `assumption1_and_assumption2_ex2`.

---

### 3. Invalid Auxiliary Identities in Section 4's Proof of Theorem 3(I) (`GweeZervos.tex:1117, 1165, 1172–1173`)

- **Compiled statement**: In the proof of Theorem 3(I), Section 4 defines $\Gamma : [\beta_+, \infty) \to (-\infty, \alpha_-]$ by $H_+(\beta) = H_-(\Gamma(\beta))$ and asserts $\Gamma(\beta_+) = \alpha_-$ (line 1117) and $H_+(\beta_+) = 0$ (lines 1165, 1172–1173).
- **Discrepancy**: Neither identity holds in general under Assumptions 1 and 2:
  1. Whenever $\beta_-(\theta) = \beta_+(\theta)$, $H_+(\beta_+(\theta), \theta)$ can be strictly positive. In Example 3 ($b = 0$, $\sigma = \sigma_0 \ne 0$, $h(y) = c y^2$, $k_\pm = K$), $H_+(\beta_+(\theta), \theta) = \frac{1}{2}\theta\sigma_0^2 K^2 > 0$, and moreover $\alpha_-(\theta) = \beta_+(\theta) = 0$.
  2. Even when $\beta_-(\theta) < \beta_+(\theta)$ and $H_+(\beta_+(\theta), \theta) = 0$, the minimum $H_-(\alpha_-(\theta), \theta)$ can still be strictly greater than $0$, so no $\alpha \le \alpha_-(\theta)$ satisfies $H_-(\alpha, \theta) = H_+(\beta_+(\theta), \theta)$ and $\Gamma$ is not defined at $\beta_+(\theta)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2509_09835.example3_HPlus_betaPlus_pos_and_alphaMinus_eq_betaPlus` in [`HJBExistence.lean`](Papers/arxiv_2509_09835/HJBExistence.lean) proves $H_+(\beta_+, \theta) = \frac{1}{2}\theta\sigma_0^2 K^2 > 0$ and $\alpha_-(\theta) = \beta_+(\theta) = 0$ for any Example 3 parameters $\sigma_0 \ne 0$, $c, K, \theta > 0$.
  - `Papers.arxiv_2509_09835.example2_no_gamma_at_betaPlus` constructs an Example 2 instance ($\gamma = 1, \mu = -10, \sigma_0 = 1, c = 1, K = 1, \theta = 10$) satisfying `Assumption1`, `Assumption2`, and $H_+(\beta_+(\theta), \theta) = 0$, while $H_-(\alpha, \theta) \ge \frac{59}{4} > 0$ for all $\alpha \le \alpha_-(\theta)$.
- **Repaired result**: Theorem 3(I) itself holds in full generality (`existsUnique_hjbFixedPointPair`, `alphaStar`, `betaStar`, `lambdaStar` in [`HJBExistence.lean`](Papers/arxiv_2509_09835/HJBExistence.lean)), proved by starting the matching map $\Gamma$ (`hjbGamma`) at the level `hjbLevelZero := max (HMinus (alphaMinus)) (HPlus (betaPlus))` on $[\beta_0(\theta), \infty)$ where $\beta_0 = \mathrm{hjbBetaStart} \ge \beta_+$.

---

### 4. Non-Divergence of $\lambda_\star'(\theta)$ as $\theta \downarrow 0$ in Lemma 5(I) (`GweeZervos.tex:1488–1489`)

- **Compiled statement**: Lemma 5(I) claims that under Assumptions 1 and 2,
  $$\lambda_\star'(\theta) > 0 \quad \text{and} \quad \lim_{\theta \downarrow 0} \lambda_\star'(\theta) = \infty.$$
- **Discrepancy**: While $\lambda_\star'(\theta) > 0$ holds, $\lambda_\star'(\theta)$ is uniformly bounded above for all $\theta > 0$ and cannot diverge to $\infty$ as $\theta \downarrow 0$. Indeed, by Theorem 3(II) we have $|w_x(y, \theta)| = |\phi'(y)/(\theta\phi(y))| \le K$ on $(\alpha_\star, \beta_\star)$, so $\bigl(\phi'(y)\bigr)^2 \le \theta^2 K^2 \phi(y)^2$. Using the uniform bound $\sigma^2(y) < C$ from Assumption 1, the eigenfunction normalization (27), and the $\theta$-derivative identity in Lemma 1,
  $$\lambda_\star'(\theta) = \frac{1}{\theta} \int_{\alpha_\star}^{\beta_\star} q(y)\bigl(\phi'(y)\bigr)^2\,\mathrm{d}y \le \frac{1}{2} C K^2 \int_{\alpha_\star}^{\beta_\star} \frac{2\theta q(y)}{\sigma^2(y)}\phi(y)^2\,\mathrm{d}y = \frac{1}{2} C K^2$$
  (strictly, since $\sigma^2(y) < C$ on the nontrivial interval $(\alpha_\star, \beta_\star)$). The misreading in `GweeZervos.tex:1527–1529` comes from treating the explicit $1/\theta$ factor in the $\theta$-derivative identity of Lemma 1 as dominating while omitting that $\phi' = \theta w'\phi$ carries an offsetting factor $\theta$.
- **Formal counterexamples**:
  - `Papers.arxiv_2509_09835.not_tendsto_deriv_lambdaStar_atTop` in [`ComparativeStatics.lean`](Papers/arxiv_2509_09835/ComparativeStatics.lean) universally refutes `Tendsto (deriv (lambdaStar ...)) (𝓝[>] 0) atTop` under arbitrary `Assumption1` and `Assumption2` inputs.
  - `Papers.arxiv_2509_09835.example3_deriv_lambdaStar_lt_half` instantiates Example 3 ($b = 0$, $\sigma = 1$, $h(x) = x^2$, $k_+ = k_- = 1$), proving $0 < \lambda_\star'(\theta) < \frac{1}{2}$ for every $\theta > 0$.
- **Repaired result**: `deriv_lambdaStar_pos` and `strictMonoOn_lambdaStar` establish the first claim of Lemma 5(I), while `deriv_lambdaStar_lt_bound` and `exists_deriv_lambdaStar_lt_bound` provide the sharp uniform bound $0 < \lambda_\star'(\theta) < \frac{1}{2} C K^2$.

---

### 5. Reversed Free-Boundary Monotonicity and Derivative Signs in Lemma 5(II) (`GweeZervos.tex:1493–1501`)

- **Compiled statement**: Under Assumptions 1 and 2 with constant $\sigma \equiv \sigma_0$ and $k_+ \equiv k_- \equiv K > 0$, Lemma 5(II) states that
  $$\alpha_\star'(\theta) < 0 \quad \text{and} \quad \beta_\star'(\theta) > 0.$$
- **Discrepancy**: For constant $\sigma \equiv \sigma_0 \ne 0$ and $k_+ \equiv k_- \equiv K > 0$, the uniform bound $\lambda_\star'(\theta) < \frac{1}{2} \sigma_0^2 K^2$ (`deriv_lambdaStar_lt_const_bound`) makes $\theta \mapsto \lambda_\star(\theta) - \frac{1}{2}\theta\sigma_0^2 K^2$ strictly decreasing (`lambdaStar_sub_half_sq_strictAnti`). Differentiating $H_-(\alpha_\star(\theta), \theta) = \lambda_\star(\theta) = H_+(\beta_\star(\theta), \theta)$ yields
  $$\frac{\partial H_-}{\partial x}\bigl(\alpha_\star(\theta), \theta\bigr)\,\alpha_\star'(\theta) = \frac{\partial H_+}{\partial x}\bigl(\beta_\star(\theta), \theta\bigr)\,\beta_\star'(\theta) = \lambda_\star'(\theta) - \frac{1}{2}\sigma_0^2 K^2 < 0.$$
  By the monotonicity conditions of Assumption 2 and Theorem 3(I) ($\alpha_\star < \alpha_-$, $\beta_+ < \beta_\star$), we have $\partial_x H_-(\alpha_\star, \theta) \le 0$ and $\partial_x H_+(\beta_\star, \theta) \ge 0$ (strictly when nondegenerate), forcing the opposite signs: $\alpha_\star$ is strictly increasing ($\alpha_\star'(\theta) > 0$) and $\beta_\star$ is strictly decreasing ($\beta_\star'(\theta) < 0$). Notice that the proof at `GweeZervos.tex:1535–1558` correctly relates $\partial_x H_- \cdot \alpha_\star'$ and $\partial_x H_+ \cdot \beta_\star'$, only omitting the sign of the common value $\lambda_\star'(\theta) - \frac{1}{2}\sigma_0^2 K^2$.
- **Formal counterexample**: `Papers.arxiv_2509_09835.example3_lemma3_II_counterexample` in [`ComparativeStatics.lean`](Papers/arxiv_2509_09835/ComparativeStatics.lean) proves for every Example 3 choice $\sigma_0 \ne 0$, $c > 0$, $K > 0$, $\theta > 0$ that `Assumption1` and `Assumption2` hold, `alphaStar` is strictly increasing, `betaStar` is strictly decreasing, $0 < \alpha_\star'(\theta)$, and $\beta_\star'(\theta) < 0$.
- **Repaired result**: `strictMonoOn_alphaStar_of_const`, `strictAntiOn_betaStar_of_const`, `hasDerivAt_alphaStar_of_const`, `deriv_alphaStar_pos_of_const`, `hasDerivAt_betaStar_of_const`, `deriv_betaStar_neg_of_const`, and `mul_deriv_alphaStar_eq_mul_deriv_betaStar_of_const` prove the sharp monotonicity and derivative formulas under constant $\sigma$ and $k_+ = k_- = K > 0$.

---

### Proof-Step & Convention Notes

- **Terminal evaluation $w(X_{T+})$ vs. $w(X_T)$ (`GweeZervos.tex:1403` vs. `1430`, and `986` vs. `1018`)**: In the proof of Lemma 2, the reflected control $\xi^{\alpha,\beta}$ is continuous on $(0, \infty)$, so $X_{T+}^{\alpha,\beta} = X_T^{\alpha,\beta}$ for every $T > 0$ (`totalCost_reflectedControl_eq_indist`). In the proof of Theorem 4, line 1403 obtains $+w(X_{T+}, \theta - \varepsilon)$ on the left-hand side and line 1430 writes $+(\theta - \varepsilon)w(X_T, \theta - \varepsilon)$ on the right-hand side without accounting for a possible jump $\Delta \xi_T$ at $t = T$. While the line 1430 inequality itself remains valid, proving it rigorously uses the pre-jump $C^2$ Itô formula (`itoTanaka_totalCost_contDiff_lt_indist` in [`ReflectedPerformance.lean`](Papers/arxiv_2509_09835/ReflectedPerformance.lean)) together with $k_\pm \ge 0$ (`Verification.lean`), which absorbs $w(X_{T+}) - w(X_T)$ into the terminal jump cost at $t = T$.
- **Standing positivity convention (`GweeZervos.tex:362`)**: Assumption 2 calls $h$ "positive", whereas Examples 2–3 take $h(x) = c x^2$ with $h(0) = 0$; [`Formulation.lean`](Papers/arxiv_2509_09835/Formulation.lean) formalizes the intended nonnegativity condition `∀ x : ℝ, 0 ≤ h x`.
- **Usual-conditions null-completeness (`GweeZervos.tex:248`)**: Section 2 assumes filtered probability spaces satisfy the usual conditions (completeness and right-continuity); Lemma 2 (`isAdmissibleControl_reflectedControl`, `performanceIndex_reflectedControl_eq` in [`ReflectedPerformance.lean`](Papers/arxiv_2509_09835/ReflectedPerformance.lean)) and Theorem 4 (`verification_main_theorem` in [`Verification.lean`](Papers/arxiv_2509_09835/Verification.lean)) carry this explicitly as `hnull : ProbabilityTheory.IsNullComplete μ Ω`.
