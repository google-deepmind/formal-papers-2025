# Optimal sub-Gaussian variance proxy for 3-mass distributions (`arXiv:2510.06132`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sections 1–4 and Appendices A–C of Atouani, Marchal, and Arbel (2025), characterizing optimal sub-Gaussian variance proxies via critical points of the centered cumulant-generating discrepancy $g_Y(\lambda; \sigma^2) = \frac{1}{2}\lambda^2\sigma^2 - M_Y(\lambda)$ and establishing closed-form and threshold results for symmetric 3-mass, asymmetric 3-mass, and discrete uniform distributions.

## Formalization Notes

Compiled source inspected: `arxive.tex` (compiled via `neutral.tex`, `arXiv:2510.06132v1`, submitted 2025-10-07). All counterexamples below are proved in [`Errata.lean`](Papers/arxiv_2510_06132/Errata.lean) on genuine probability measures satisfying every standing and local assumption of the paper, alongside sharp amended theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement Discrepancies

#### 1. Second-derivative asymptotics in `AsymptInf` (Proposition 2.1)

- **Source location**: Section 2, `AsymptInf` (`arxive.tex:174–175`); Appendix A (`arxive.tex:644–646`).
- **Note**: Proposition `AsymptInf` assumes only that $M_Y$ is smooth and $M_Y(\lambda) = o(\lambda^2)$ as $\lambda \to \pm\infty$, and concludes both sub-Gaussianity (together with $g_Y(\lambda; \sigma^2) \to +\infty$ and $g_Y'(\lambda; \sigma^2) \to \pm\infty$) and $g_Y''(\lambda; \sigma^2) \to \sigma^2$ as $\lambda \to \pm\infty$. While sub-Gaussianity and the zeroth/first-derivative limits follow unconditionally from smoothness and $M_Y(\lambda) = o(\lambda^2)$, the second-derivative limit $g_Y''(\lambda; \sigma^2) \to \sigma^2$ (equivalently $M_Y''(\lambda) \to 0$) does not hold in general without a stronger assumption such as bounded support.
- **Lean counterexample**: `Papers.arxiv_2510_06132.erratum_asymptInf_secondDeriv` (`Errata.lean`) constructs the unbounded discrete probability measure `sparseExpMeasure` supported on $\mathbb{N} \subset \mathbb{R}$ with point masses proportional to $e^{-k^3}$. It verifies `IsProbabilityMeasure`, `integrableExpSet = Set.univ`, `ContDiff ℝ ⊤ (centeredCGF id sparseExpMeasure)`, and $M_Y(\lambda) = o(\lambda^2)$ as $|\lambda| \to \infty$, while proving $M_Y''((k+1)^3 - k^3) \ge \frac{1}{6}$ for all $k \ge 1$ so that $g_Y''(\lambda; s)$ fails to converge to $s$ for every $s \in \mathbb{R}$.
- **Amended formalization**: `asymptInf_subgaussian` and the $g_Y, g_Y'$ limits (`GeneralCharacterization.lean`) require only smooth $M_Y$ and $M_Y(\lambda) = o(\lambda^2)$; the full limit including $g_Y''(\lambda; s) \to s$ is proved under bounded support in `asymptInf_bounded` (`BoundedSupport.lean`).

#### 2. Endpoint $\sigma^2 = \operatorname{Var}[Y]$ with one zero in `Prop01Zeros` (Proposition 2.5)

- **Source location**: Section 2, `Prop01Zeros` (`arxive.tex:211–212`); Appendix A (`arxive.tex:665–667`).
- **Note**: `Prop01Zeros` asserts that if $g_Y''(\cdot; \sigma^2)$ has zero or one zero on $\mathbb{R}_+^*$ and $\sigma^2 \ge \operatorname{Var}[Y]$, then $g_Y(\cdot; \sigma^2) > 0$ on $\mathbb{R}_+^*$ (and similarly on $\mathbb{R}_-^*$). When $\sigma^2 = \operatorname{Var}[Y]$, one has $g_Y''(0; \operatorname{Var}[Y]) = 0$, so $g_Y''(\cdot; \operatorname{Var}[Y])$ can be strictly negative on $(0, z_1)$ and change sign at a unique positive zero $z_1 > 0$, making $g_Y$ negative on $(0, z_1]$.
- **Lean counterexample**: `Papers.arxiv_2510_06132.erratum_prop01Zeros_eq_variance` (`Errata.lean`) verifies that `threeMassMeasure 1 (1/12) (1/12)` satisfies all hypotheses of Proposition `Prop01Zeros` at $s = \frac{1}{6} = \operatorname{Var}[Y]$, with a unique positive zero of $g_Y''(\cdot; \frac{1}{6})$, yet $g_Y(\lambda_0(1/12); \frac{1}{6}) < 0$.
- **Amended formalization**: `Prop01Zeros.lean` establishes positivity on $\mathbb{R}_\pm^*$ both for zero zeros under $\sigma^2 \ge \operatorname{Var}[Y]$ (`prop01Zeros_no_zero_pos`, `prop01Zeros_no_zero_neg`) and for at most one zero under strict inequality $\sigma^2 > \operatorname{Var}[Y]$ (`prop01Zeros_atMostOne_pos`, `prop01Zeros_atMostOne_neg`).

#### 3. Hypothesis quantifier, local-minimum interval, and $\sigma^2 < \operatorname{Var}[Y]$ threshold in `LemmaNumber`, `LemmaNumber2`, and `LemmaMerged`

- **Source location**: Section 2, `LemmaMerged` (`arxive.tex:217–222`); Appendix A, `LemmaNumber` and `LemmaNumber2` (`arxive.tex:669–702`).
- **Note**:
  1. `LemmaNumber` assumes that *for every* $\sigma^2 \in (\operatorname{Var}[Y], +\infty)$ (and `LemmaMerged` for every $\sigma^2 > 0$), $g_Y''(\cdot; \sigma^2)$ has *exact* two positive zeros $(\lambda_1(\sigma), \lambda_2(\sigma))$. On 3-mass distributions, $g_Y''(\cdot; s)$ has zero positive zeros for $s \ge \sigma_1^2(p)$ (and only one positive zero at $s = \operatorname{Var}[Y]$ in the symmetric case $p < \frac{1}{6}$), so the exact-two-zeros quantifier is not satisfied across the intended range.
  2. When $\sigma^2 > \operatorname{Var}[Y]$ and $g_Y''(\cdot; \sigma^2)$ has two positive zeros $0 < \lambda_1(\sigma) < \lambda_2(\sigma)$, $g_Y''$ is positive on $[0, \lambda_1) \cup (\lambda_2, \infty)$ and negative on $(\lambda_1, \lambda_2)$, so $g_Y'$ achieves its local minimum at $\lambda_2(\sigma)$ rather than $\lambda_1(\sigma)$. Consequently, any local minimum $\lambda_m(\sigma) > 0$ of $g_Y(\cdot; \sigma^2)$ must satisfy $\lambda_m(\sigma) > \lambda_2(\sigma)$, rather than $\lambda_m(\sigma) \in (\lambda_1(\sigma), \lambda_2(\sigma))$ as stated at `arxive.tex:672` (and in the proof at `arxive.tex:681`).
  3. The second bullet of `LemmaMerged` (`arxive.tex:220`) states across $\sigma^2 > 0$ that $g_Y(\cdot; \sigma^2)$ may become negative on $\mathbb{R}_+$ *if and only if* the system $g_Y(\lambda; \sigma_c^2) = 0 = g_Y'(\lambda; \sigma_c^2)$ has a unique positive solution $(\lambda_0, \sigma_c^2)$ and $\sigma^2 < \sigma_c^2$. However, for $0 < \sigma^2 < \operatorname{Var}[Y]$ one always has $g_Y(0; \sigma^2) = g_Y'(0; \sigma^2) = 0$ and $g_Y''(0; \sigma^2) = \sigma^2 - \operatorname{Var}[Y] < 0$, so $g_Y(\cdot; \sigma^2)$ takes strictly negative values on $\mathbb{R}_+^*$ near $0$ even when no positive critical solution $(\lambda_0, \sigma_c^2)$ exists.
- **Lean counterexamples**:
  - `Papers.arxiv_2510_06132.erratum_lemmaNumber_zeroLoc` (`Errata.lean`) shows on `threeMassMeasure 1 (1/12) (1/12)` that $g_Y''(\cdot; \sigma_1^2(1/12) + 1)$ has no positive zeros, and that at the unique critical pair $(\lambda_c, s_c)$ with $s_c > \operatorname{Var}[Y]$, the exact positive zeros satisfy $0 < \lambda_1 < \lambda_2 < \lambda_c$ (counterexample to $\lambda_c \in (\lambda_1, \lambda_2)$).
  - `Papers.arxiv_2510_06132.erratum_lemmaMerged_lt_variance` (`Errata.lean`) shows on `threeMassMeasure 1 (1/100) (1/2)` that $M_Y$ is smooth with $M_Y(\lambda) = o(\lambda^2)$, $g_Y''(\cdot; s)$ has at most two positive zeros for every $s > 0$, and $g_Y(\lambda; s) = 0 = g_Y'(\lambda; s)$ has no solution on $\mathbb{R}_+^* \times \mathbb{R}_+^*$, yet for $t = \frac{1}{10} \in (0, \operatorname{Var}[Y])$ there exists $x > 0$ with $g_Y(x; \frac{1}{10}) < 0$.
- **Amended formalization**: `HalfLineAnalysis.lean` and `HalfLineMerged.lean` relax "exact two zeros for all $s$" to "at most two zeros on the half-line for every $s > 0$", prove absence of positive/negative critical solutions across $0 < s \le \operatorname{Var}[Y]$ and uniqueness with $\operatorname{Var}[Y] < s_c$ on $\mathbb{R}_\pm^* \times \mathbb{R}_+^*$, prove $\lambda_2 < \lambda_c$ (`lemmaNumber_pointwise_pos`), and state the half-line nonnegativity threshold across $t \ge \operatorname{Var}[Y]$ (`lemmaMerged_repaired_pos`, `lemmaMerged_repaired_neg`).

#### 4. Support-scale factor $a^2$ and Section 3.1 intermediate estimates in `TheoSymmetric3mass`

- **Source location**: Section 3.1, `TheoSymmetric3mass` (`arxive.tex:319–346`) and derivation (`arxive.tex:272, 291`).
- **Discrepancies**:
  1. `TheoSymmetric3mass` takes $X$ supported on $\{-a, 0, a\}$ with $a > 0$ (`arxive.tex:320`), yet omits the factor $a^2$ in $\sigma_{\mathrm{opt}}^2 = \operatorname{Var}[X] = 2p$ (`arxive.tex:325`) and $\operatorname{Var}[X] = 2p < \sigma_{\mathrm{opt}}^2 < \sigma_1^2$ (`arxive.tex:346`), which correspond to the normalized case $a = 1$.
  2. In the derivation, `arxive.tex:272` writes $N_p(\lambda) = 4p^2 + 4p - 1 + 2p(1-2p)\cosh\lambda \ge 1$ for all $\lambda \in \mathbb{R}$ (whereas $N_{1/12}(0) = -\frac{1}{2} < 1$; the lower bound $\ge 1$ applies to the denominator $2p\cosh\lambda + 1 - 2p$), and `arxive.tex:291` writes $g'_{\sigma,p}(\lambda_0) = \sigma^2 \lambda_0 \sqrt{(1-6p)(1+2p)(1-4p)} > 0$ for $\sigma^2 \in (2p, \sigma_1^2(p))$, whereas $g'_{\sigma,p}(\lambda_0) < 0$ at $\sigma^2 = 2p$ and in a neighborhood above $2p$.
- **Lean counterexamples**: `erratum_theoSymmetric3mass_scale` checks `threeMassMeasure 2 (1/4) (1/4)` ($a = 2, p = \frac{1}{4}$), proving $\operatorname{Var}[X] = \sigma_{\mathrm{opt}}^2[X] = 2 \ne 2 \cdot \frac{1}{4}$; `erratum_symm_remarks` verifies `symmNp (1/12) 0 < 1` and $g'(\lambda_0(1/12); s) < 0$ at $s = \frac{1}{6}$ and for some $s \in (\frac{1}{6}, \sigma_1^2(\frac{1}{12}))$.
- **Amended formalization**: `theoSymmetric3mass` (`SymmetricThreeMass.lean`) restores the $a^2$ scaling factor throughout both regimes.

#### 5. Root signs in `lemma:lambda_ordering` (Lemma 3.4)

- **Source location**: Section 3.2.2, `lemma:lambda_ordering` (`arxive.tex:432–435`); Appendix B (`arxive.tex:717–735`).
- **Note**: Under $p_1, p_2 \in (0, 1)$, $p_1 + p_2 < 1$, $p_2 \ge p_1$, and $(1 - p_1 - p_2)^2 > 16 p_1 p_2$, `lemma:lambda_ordering` claims that $N_{p_1, p_2}$ has two *positive* roots (and `arxive.tex:720` writes denominator $2p_1p_2$ rather than $2p_2p_3$ in the quadratic formula for $e^{\lambda_\pm}$). In fact, the smaller root $\lambda_-$ always satisfies $\lambda_- < \lambda_0 \le 0$ (strictly negative), and $\lambda_+ > 0$ holds if and only if $N_{p_1, p_2}(0) < 0$; when $N_{p_1, p_2}(0) > 0$, both roots are strictly negative and $N_{p_1,p_2} > 0$ on $[0, \infty)$.
- **Lean counterexample**: `Papers.arxiv_2510_06132.erratum_lambda_ordering` (`Errata.lean`) proves that `(p₁, p₂) = (1/12, 1/12)` satisfies all hypotheses yet has a strictly negative root of `asymN`, while `(p₁, p₂) = (1/100, 3/5)` satisfies all hypotheses yet has `asymN > 0` everywhere on $[0, \infty)$ and two distinct strictly negative roots.
- **Amended formalization**: `lemma_lambda_ordering_repaired` (`AsymmetricThreeMassRegime2.lean`) proves the exact factorization, the ordering $\lambda_- < \lambda_0 \le 0$ and $\lambda_0 < \lambda_+$, the symmetry identity $\lambda_- + \lambda_+ = 2\lambda_0$, and the threshold equivalence $0 < \lambda_+ \leftrightarrow N_{p_1,p_2}(0) < 0$.

#### 6. No-positive-zero branch and moment remark in `TheoRegime2` (Theorem 3.5)

- **Source location**: Section 3.2.2, `TheoRegime2` and following Remark (`arxive.tex:452–464`).
- **Discrepancies**:
  1. The second bullet of `TheoRegime2` (`arxive.tex:459`) states that when $F$ has no positive zero on $\mathbb{R}_+^*$, $\sigma_{\mathrm{opt}}^2 = \frac{2(p_2 - p_1)}{\ln(p_2/p_1)}$. However, even when $F$ has no positive zero, $\operatorname{Var}[Y]$ can exceed $\frac{2(p_2-p_1)}{\ln(p_2/p_1)}$, and even when $\operatorname{Var}[Y] < \frac{2(p_2-p_1)}{\ln(p_2/p_1)}$, negative-half-line critical points in $\mathcal{S}_{c,-}^*$ can produce a larger variance proxy requirement so that $\sigma_{\mathrm{opt}}^2 > \frac{2(p_2-p_1)}{\ln(p_2/p_1)}$. (Similarly, in the positive-zero bullet at `arxive.tex:457`, the maximum over $\mathcal{S}_{c}^* \cup \{\operatorname{Var}[Y]\}$ includes $\operatorname{Var}[Y]$ and any negative-half-line critical values in $\mathcal{S}_{c,-}^*$, besides $a^2$ scaling.)
  2. The Remark (`arxive.tex:463–464`) writes the bracketed condition $\frac{1}{3} M_4[Y] \operatorname{Var}[Y]^2 > 0$ (omitting the subtraction sign in $\frac{1}{3} M_4[Y] - \operatorname{Var}[Y]^2 > 0$ from the Taylor expansion directly preceding it) and states $p > \frac{1}{6}$ in place of $p < \frac{1}{6}$ as the symmetric specialization of $p_3 > 4\sqrt{p_1 p_2}$.
- **Lean counterexamples**:
  - `erratum_theoRegime2_noPosZero_fails` (`Errata.lean`) proves that `(1/100, 1/2)` has $F(\lambda) \ne 0$ for all $\lambda > 0$ yet $\frac{2(p_2-p_1)}{\ln(p_2/p_1)} < \operatorname{Var}[Y] \le \sigma_{\mathrm{opt}}^2$, and `(1/100, 11/20)` has $F(\lambda) \ne 0$ for all $\lambda > 0$ and $\operatorname{Var}[Y] < s_{\mathrm{sym}}$, yet $g_Y(-2; s_{\mathrm{sym}}) < 0$ so $s_{\mathrm{sym}} < \sigma_{\mathrm{opt}}^2$.
  - `erratum_theoRegime2_remark_moments` (`Errata.lean`) checks both symmetric `p₁ = p₂ = 1/5` (counterexample to $p > \frac{1}{6}$ as the symmetric specialization of $1 - p_1 - p_2 > 4\sqrt{p_1 p_2}$) and the asymmetric Regime 2 witness `(p₁, p₂) = (1/16, 5/16)` (satisfying $4\sqrt{p_1 p_2} < 1 - p_1 - p_2$, $M_3 = 0$, and $\frac{1}{3} M_4 \operatorname{Var}^2 > 0$, yet $\frac{1}{3} M_4 - \operatorname{Var}^2 < 0$ with $F(\lambda) \ne 0$ for all $\lambda > 0$).
- **Amended formalization**: `theoRegime2_repaired`, `asymF_exists_pos_zero_of_moments`, and `theoRegime2_symmetric_case` (`AsymmetricThreeMassRegime2.lean`).

### Formalization & Proof Notes (True Statements)

- **`TheoRegime1` (`arxive.tex:406–409`)**: Stated in Section 3.2.1 following the normalization $Y = X / a$ (`arxive.tex:351`) and written as $\frac{2(p_2 - p_1)}{\ln p_2 - \ln p_1}$; `theoRegime1` (`AsymmetricThreeMassBasic.lean`) explicitly handles both $p_1 \ne p_2$ (with $a^2$ scaling) and $p_1 = p_2$ ($\sigma_{\mathrm{opt}}^2[X] = \operatorname{Var}[X] = 2 a^2 p_1$).
- **`lemma:neg_third_deriv` (`arxive.tex:813–851`)**: The lemma statement itself holds as written for all $N \ge 2$ and $\lambda > 0$. In the source proof (`arxive.tex:839–841`), the inequality between negative expressions $\frac{e^{\lambda N}(1+e^{\lambda N})}{(1-e^{\lambda N})^3} > \frac{e^\lambda(1+e^\lambda)}{(1-e^\lambda)^3}$ is multiplied on the left by $N^3 \ge 8$; `DiscreteUniform.lean` (`lemma_neg_third_deriv`) proves the true statement directly via the strict anti-monotonicity of $s \mapsto 2 s^3 \cosh s / \sinh^3 s$ on $(0, \infty)$.

## Source & Attribution

- **Title**: *Optimal sub-Gaussian variance proxy for 3-mass distributions*
- **Author(s)**: Soufiane Atouani, Olivier Marchal, Julyan Arbel
- **Copyright**: Copyright © 2025 Soufiane Atouani, Olivier Marchal, Julyan Arbel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06132 (`arXiv:2510.06132v1`, submitted 2025-10-07); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All definitions, propositions, lemmas, theorems, and corollaries in Sections 1–4 and Appendices A–C of `arxive.tex` (compiled from `neutral.tex`) are formalized inside `namespace Papers.arxiv_2510_06132`.
  - Section 5 (`Software implementation`) and Section 6 (`Discussion`) contain software engineering descriptions and open research remarks with no formal mathematical claims and are out of formal scope.
  - Figures 1–4 illustrate PMFs, critical-point plots, and regime regions; the underlying analytical definitions and inequalities (`threeMassMeasure`, `unifAffineMeasure`, `critLambdaSet`, `critProxySet`, `symmSigmaOneSq`, `symmSigmaTwoSq`, `p_3 ≶ 4 √(p_1 p_2)`, `gFun`) are formalized directly.
- **Amended statement discrepancies**: Six compiled-source statement discrepancies (including omitted boundedness in Proposition 2.1's second-derivative limit, strictness `σ² > Var[Y]` in Proposition 2.5 with one zero, two-zeros quantifier scope, local-minimum interval `(λ₂, ∞)`, and `σ² ≥ Var[Y]` threshold restriction in Lemmas A.1–A.2 and Proposition 2.6, omitted `a²` scaling in Theorem 3.1, root signs in Lemma 3.4, and missing variance/negative-half-line terms and moment-remark signs in Theorem 3.5) are documented with compiling genuine-carrier counterexamples in `## Formalization Notes` and proved in repaired sharp form.

## Canonical Upstream Carriers

All statements use existing `Mathlib` and `TauCeti` probability carriers directly:

- `ProbabilityTheory.HasSubgaussianMGF` (`Mathlib.Probability.Moments.SubGaussian`)
- `ProbabilityTheory.mgf`, `ProbabilityTheory.cgf`, `ProbabilityTheory.integrableExpSet` (`Mathlib.Probability.Moments.Basic`, `IntegrableExpMul`, `MGFAnalytic`)
- `ProbabilityTheory.variance` (`Mathlib.Probability.Moments.Variance`)
- `MeasureTheory.Measure.tilted`, `ProbabilityTheory.integral_tilted_mul_self`, `ProbabilityTheory.variance_tilted_mul` (`Mathlib.Probability.Moments.Tilted`)
- `ProbabilityTheory.HasLaw` (`Mathlib.Probability.HasLaw`)
- `TauCeti.Probability.categoricalMeasure` (`TauCeti.Probability.Distributions.Categorical.Basic`)
- `ProbabilityTheory.uniformOn` on integer intervals (`TauCeti.Probability.Distributions.Uniform.IntegerInterval`)

## Module-to-Section Map

| Module | Source section | Key formalized declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2510_06132/Defs.lean) | Sec. 1, Sec. 2 (Eq. 2), Sec. 3 intro | `IsVarianceProxy`, `IsSubgaussian`, `optimalVarianceProxy`, `IsStrictlySubgaussian`, `variance_le_optimalVarianceProxy`, `optimalVarianceProxy_const_mul_add`, `centeredCGF`, `gFun`, `critLambdaSet`, `critProxySet`, `threeMassMeasure` |
| [`GeneralCharacterization.lean`](Papers/arxiv_2510_06132/GeneralCharacterization.lean) | Sec. 2 (`AsymptInf`, `GeneralCharac`), App. A | `asymptInf_subgaussian`, `asymptInf_tendsto_gFun_atTop`, `asymptInf_tendsto_gFun_atBot`, `asymptInf_tendsto_deriv_gFun_atTop`, `asymptInf_tendsto_deriv_gFun_atBot`, `generalCharac` |
| [`BoundedSupport.lean`](Papers/arxiv_2510_06132/BoundedSupport.lean) | Sec. 2 (`AsymptInf`), App. A | `integrableExpSet_sub_mean_eq_univ_of_bounded`, `tendsto_centeredCGF_div_sq_of_bounded`, `asymptInf_bounded` |
| [`Prop01Zeros.lean`](Papers/arxiv_2510_06132/Prop01Zeros.lean) | Sec. 2 (`Prop01Zeros`), App. A | `prop01Zeros_no_zero_pos`, `prop01Zeros_no_zero_neg`, `prop01Zeros_atMostOne_pos`, `prop01Zeros_atMostOne_neg` |
| [`HalfLineAnalysis.lean`](Papers/arxiv_2510_06132/HalfLineAnalysis.lean) | App. A (`LemmaNumber`) | `lemmaNumber_pointwise_pos`, `lemmaNumber_repaired_pos`, `lemmaNumber_repaired_neg` |
| [`HalfLineMerged.lean`](Papers/arxiv_2510_06132/HalfLineMerged.lean) | Sec. 2 (`LemmaMerged`), App. A (`LemmaNumber2`) | `lemmaNumber2_repaired_pos`, `lemmaNumber2_repaired_neg`, `lemmaMerged_repaired_pos`, `lemmaMerged_repaired_neg` |
| [`SymmetricThreeMass.lean`](Papers/arxiv_2510_06132/SymmetricThreeMass.lean) | Sec. 3.1 (`TheoSymmetric3mass`) | `symmThreeMass_rademacher`, `symmThreeMass_strict_of_ge_one_sixth`, `symmSigmaOneSq`, `existsUnique_symmSigmaTwoSq`, `existsUnique_symmCrit_pos`, `theoSymmetric3mass` |
| [`AsymmetricThreeMassBasic.lean`](Papers/arxiv_2510_06132/AsymmetricThreeMassBasic.lean) | Sec. 3.2 intro, Sec. 3.2.1 (`TheoRegime1`, `Strictsub-GaussianityRegime1`), App. B | `asymU0`–`asymU3`, `asymN`, `asymP`, `asymDelta`, `asymLambdaZero`, `theoRegime1`, `strictSubgaussianityRegime1`, `strictSubgaussianityRegime1_symm_iff` |
| [`AsymmetricThreeMassRegime2.lean`](Papers/arxiv_2510_06132/AsymmetricThreeMassRegime2.lean) | Sec. 3.2.2 (`lemma:lambda_ordering`, `TheoRegime2`) | `asymRootMinus`, `asymRootPlus`, `lemma_lambda_ordering_repaired`, `asymF`, `asymCritProxy`, `asymCritProxyNegSet`, `theoRegime2_repaired`, `asymF_exists_pos_zero_of_moments`, `theoRegime2_symmetric_case` |
| [`DiscreteUniform.lean`](Papers/arxiv_2510_06132/DiscreteUniform.lean) | Sec. 4 (`TheoRDisceteDistribution`), App. C | `unifStdMeasure`, `unifAffineMeasure`, `unifLogPart`, `unifTilted`, `lem_log_partition_moments`, `lemma_neg_third_deriv`, `theoDiscreteUniform`, `theoDiscreteUniform_uniformOn`, `theoDiscreteUniform_uniformOn_image` |
| [`Errata.lean`](Papers/arxiv_2510_06132/Errata.lean) | Discrepancies 1–6 | `erratum_asymptInf_secondDeriv`, `erratum_prop01Zeros_eq_variance`, `erratum_lemmaNumber_zeroLoc`, `erratum_lemmaMerged_lt_variance`, `erratum_theoSymmetric3mass_scale`, `erratum_symm_remarks`, `erratum_lambda_ordering`, `erratum_theoRegime2_noPosZero_fails`, `erratum_theoRegime2_remark_moments` |
| [`../arxiv_2510_06132.lean`](Papers/arxiv_2510_06132/) | All sections | Root module re-exporting all submodules |

## Building & Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2510_06132
```
