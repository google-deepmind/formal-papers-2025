# Tight Bounds on the Binomial CDF, and the Minimum of i.i.d. Binomials, in terms of KL-Divergence (`arXiv:2502.18611v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Xiaohan Zhu, Mesrob I. Ohannessian, and Nathan Srebro, *Tight Bounds on the Binomial CDF, and the Minimum of i.i.d Binomials, in terms of KL-Divergence*, `arXiv:2502.18611v1` (`main.tex`).

Both the Binomial tail lemma (Lemma 1, lines 43–52) and the main concentration theorem for the minimum of i.i.d. Binomials (Theorem 1, lines 216–222), together with the first remark (lines 309–311), hold as stated for all $n \ge 1$, $p \in (0, 1)$, and $\delta \in (0, 1)$. Below we record one scope clarification regarding the second remark at the end of the note.

---

### 1. Second Remark (`main.tex`, lines 313–314): One-Sided vs. Two-Sided Upper Bound Under Heterogeneous Marginals $p_i \ge p$

- **Source location**: `main.tex` (`arXiv:2502.18611v1`), second unlabelled remark, lines 313–314:
  > *The upper bound in Theorem 1 does not rely on $X_i$ being independent, nor even identically distributed. In fact, as long as $X_i \sim \frac{1}{n}\textnormal{Bin}(n, p_i)$ marginally with $p_i \geq p$, the upper bound still holds.*

- **Mathematical note**:
  - In Theorem 1, the stated event includes both $Z < p$ and the upper inequality $\mathrm{KL}(Z \Vert p) \le (\log_2 r + \Delta(\delta, p, n)) / n$ for $Z = \min_{i = 1, \dots, r} X_i$. As observed in the proof of Theorem 1 (line 252, *"we generally don't have $A \subseteq U$"*), $z \mapsto \mathrm{KL}(z \Vert p)$ is strictly decreasing on $[0, p]$ and strictly increasing on $[p, 1]$.
  - In the i.i.d. setting $p_i = p$, independence forces $Z \le b < p$ with probability at least $1 - \delta / 2$, keeping $Z$ on the decreasing branch $[0, p)$. Under heterogeneous marginals $p_i \ge p$, however, when $p_i$ is close to $1$ while $p$ is small, $Z$ concentrates near $1 > p$, where $\mathrm{KL}(Z \Vert p)$ approaches $\mathrm{KL}(1 \Vert p) = \log_2(1 / p)$ and can exceed $(\log_2 r + \Delta(\delta, p, n)) / n$.
  - As the remainder of the remark indicates (lines 314–318, describing the guarantee as a *"one sided concentration guarantee ... ensuring that all ... empirical measurements are ... not much smaller than their expectation"*, matching Equation (4) of McAllester 2003 / Langford and Seeger 2002), the union bound and stochastic monotonicity of Binomial lower tails establish the **one-sided lower-tail** upper bound: whenever $Z \le p$, $\mathrm{KL}(Z \Vert p) \le (\log_2 r + \Delta(\delta, p, n)) / n$ (equivalently $\mathrm{KL}(\min(Z, p) \Vert p) \le (\log_2 r + \Delta_{\mathrm{upper}}(\delta, n)) / n$) with probability at least $1 - \delta / 2$, without any independence or identical-distribution assumption.
  - Moreover, when the marginals are identical ($p_i = p$) and $\Delta(\delta, p, n) < \log_2 r$, even the two-sided inequality $\mathrm{KL}(Z \Vert p) \le (\log_2 r + \Delta_{\mathrm{upper}}(\delta, n)) / n$ continues to hold without independence (by bounding the upper tail $Z > p$ via $X_1 \ge Z$), whereas $Z < p$ still requires independence.

- **Compiling Lean counterexamples ([`NonIIDPacBayes.lean`](Papers/arxiv_2502_18611/NonIIDPacBayes.lean))**:
  - `Papers.arxiv_2502_18611.counterexample_heterogeneous_twoSided_klBits`: sets $n = 3$, $r = 1025$, $p = 1 / 128$, $p_i = 1 - 1 / 16384 \ge p$, and $\delta = 1 / 2$ on the independent product space `Measure.pi (fun _ : Fin 1025 ↦ scaledBinomial 3 q)`. Verifies all hypotheses of Theorem 1 in the non-degenerate main regime ($\Delta(\delta, p, n) = 10 < \log_2 1025$ and $(\log_2 1025 - \Delta(\delta, p, n)) / 3 \le \mathrm{KL}(0 \Vert p)$), while proving both $\mathbb{P}(Z < p) < 1 - \delta$ and $\mathbb{P}(\mathrm{KL}(Z \Vert p) \le (\log_2 1025 + \Delta(\delta, p, n)) / 3) < 1 - \delta$.
  - `Papers.arxiv_2502_18611.counterexample_dependent_ident_sampleMin_lt`: sets $n = 1$, $r = 256$, $p = 1 / 2$, and $\delta = 1 / 4$ with identical comonotonic coordinates $X_i(\omega) = \omega$ under `scaledBinomial 1 (1 / 2)`, satisfying $\Delta(\delta, p, n) = 7 < 8 = \log_2 256$ and $(\log_2 256 - \Delta(\delta, p, n)) / 1 \le \mathrm{KL}(0 \Vert p)$, and shows $\mathbb{P}(\mathrm{KL}(Z \Vert p) \le (\log_2 256 + \Delta_{\mathrm{upper}}(\delta, 1)) / 1) \ge 1 - \delta$ while $\mathbb{P}(Z < p) = 1 / 2 < 3 / 4 = 1 - \delta$.

- **Amended statements ([`NonIIDPacBayes.lean`](Papers/arxiv_2502_18611/NonIIDPacBayes.lean))**:
  - `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_oneSidedKLBits_chernoff`, `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_oneSidedKLBits_le`, and `Papers.arxiv_2502_18611.min_noniid_scaledBinomial_klBits_le_of_le`: prove the non-independent heterogeneous ($p_i \ge p$) one-sided upper bounds in both Chernoff and Theorem 1 slack forms.
  - `Papers.arxiv_2502_18611.min_dependent_ident_scaledBinomial_klBits_le`: proves the non-independent identical-marginal ($p_i = p$) two-sided KL upper bound under $\Delta(\delta, p, n) < \log_2 r$.
  - `Papers.arxiv_2502_18611.pacBayes_pointMass_empRisk_oneSidedKLBits_chernoff` and `Papers.arxiv_2502_18611.pacBayes_pointMass_empRisk_oneSidedKLBits`: specialize the non-independent heterogeneous bound to empirical risks of $r$ binary predictors evaluated on a shared i.i.d. sample.

## Source & Attribution

- **Title**: *Tight Bounds on the Binomial CDF, and the Minimum of i.i.d Binomials, in terms of KL-Divergence*
- **Author(s)**: Xiaohan Zhu (Department of Statistics, The University of Chicago), Mesrob I. Ohannessian (Department of Electrical and Computer Engineering, The University of Illinois at Chicago), and Nathan Srebro (Toyota Technological Institute at Chicago)
- **Copyright**: Copyright © 2025 Xiaohan Zhu, Mesrob I. Ohannessian, and Nathan Srebro (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2502.18611v1 (`arXiv:2502.18611v1`, dated `2025-02-25`; compiled LaTeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under [`Papers/arxiv_2502_18611.lean`](Papers/arxiv_2502_18611/) and [`Papers/arxiv_2502_18611/`](.) together with this `README.md` constitute an AI-generated formalization adapted from `arXiv:2502.18611v1` by translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical statements in `main.tex` (`arXiv:2502.18611v1`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external axiomatized pillars, and no open-conjecture hypotheses:

- **Base-2 KL divergence and scaled Binomial distribution**: `Papers.arxiv_2502_18611.klBits` models $\mathrm{KL}(\alpha \Vert \beta) = \alpha \log_2 \frac{\alpha}{\beta} + (1 - \alpha) \log_2 \frac{1 - \alpha}{1 - \beta}$ in bits and is proved equal to the relative entropy `InformationTheory.klDiv` between `ProbabilityTheory.bernoulliMeasure` laws divided by $\ln 2$ (`klBits_coe_eq_toReal_binaryKL_div_log_two`). `Papers.arxiv_2502_18611.scaledBinomial n p` is the pushforward of `ProbabilityTheory.binomial n p` under $k \mapsto k / n$, realized as the empirical mean of $n$ independent Bernoulli trials (`hasLaw_empiricalMean_bernoulli`).
- **Method of types and Binomial CDF sandwich (Lemma 1)**: Binary type classes `binaryTypeClass n k` on `Fin n → Bool` satisfy the exact finite-sample Cover–Thomas probability bounds (`choose_mul_pow_le_rpow_klBits`, `one_div_add_one_mul_rpow_klBits_le_choose_mul_pow`, `one_div_sq_add_one_mul_rpow_klBits_le_choose_mul_pow`), yielding the Sanov/Chernoff upper bounds (Eq. (1)), the rounded-type lower bound (Eq. (*)), the binary-entropy perturbation bound (Eq. (eq:cdflower), proved directly via `binEntropyBits_sub_le` for all $n \ge 1$), and the two-sided finite-sample Binomial CDF guarantee (`logb_prob_scaledBinomial_le_mem_Icc`).
- **Concentration of the minimum of i.i.d. Binomials (Theorem 1)**: For $X_1, \dots, X_r$ mutually independent with marginal law `scaledBinomial n p` and $Z = \min_{i} X_i$ (`sampleMin X`), `min_iid_scaledBinomial_klBits` proves both the main two-sided concentration regime ($\mathrm{KL}(0 \Vert p) \ge (\log_2 r - \Delta(\delta, p, n)) / n$) and the boundary zero-collapse regime ($\mathrm{KL}(0 \Vert p) < (\log_2 r - \Delta(\delta, p, n)) / n$), alongside the sharper asymmetric form with $\log_2 \ln(2 / \delta)$ (`min_iid_scaledBinomial_klBits_sharp`).
- **Remarks on asymmetric slack, non-i.i.d. marginals, and PAC-Bayes**: Formalizes omission of $[\log_2 \frac{p}{1 - p}]_+$ in both upper bounds (lines 309–311), stochastic monotonicity of Binomial lower tails (`scaledBinomial_real_Iic_anti`), one-sided concentration for arbitrarily coupled heterogeneous marginals $p_i \ge p$ (`min_noniid_scaledBinomial_oneSidedKLBits_le`, `min_noniid_scaledBinomial_klBits_le_of_le`), two-sided concentration for arbitrarily coupled identical marginals $p_i = p$ (`min_dependent_ident_scaledBinomial_klBits_le`), and uniform-prior point-mass PAC-Bayes concentration for empirical risks of $r$ binary predictors on a shared sample (`pacBayes_pointMass_empRisk_oneSidedKLBits`). Two uncompiled `\iffalse ... \fi` blocks in `main.tex` (lines 104–176 and 178–214) are excluded as non-compiled LaTeX.

## Module Mapping

| Source Location (`main.tex`, `arXiv:2502.18611v1`) | Module | Key Declarations (`Papers.arxiv_2502_18611.*`) |
|:--- |:--- |:--- |
| Lines 42–98 (Lemma 1, Eq. (1), Eq. (*), Eq. (eq:cdflower)) | [`BinomialTail.lean`](Papers/arxiv_2502_18611/BinomialTail.lean) | `klBits`, `binEntropyBits`, `scaledBinomial`, `binaryTypeClass`, `hasLaw_empiricalMean_bernoulli`, `logb_prob_scaledBinomial_le_upper_sanov`, `logb_prob_scaledBinomial_le_lower_rounded`, `logb_prob_scaledBinomial_le_lower`, `logb_prob_scaledBinomial_le_mem_Icc` |
| Lines 216–307 (Theorem 1, Eq. (eq:KLap), Eq. (eq:indep), Eq. (eq:expbd), Eq. (eq:KLbp)) | [`MinimumIID.lean`](Papers/arxiv_2502_18611/MinimumIID.lean) | `klDelta`, `sampleMin`, `klLowerSharp`, `prob_sampleMin_gt_eq_pow`, `prob_sampleMin_gt_le_exp_rpow`, `min_iid_scaledBinomial_klBits_sharp`, `min_iid_scaledBinomial_klBits`, `min_iid_scaledBinomial_eq_zero`, `min_iid_scaledBinomial_klBits_mem_Icc` |
| Lines 309–311 (first remark) | [`BinomialTail.lean`](Papers/arxiv_2502_18611/BinomialTail.lean), [`MinimumIID.lean`](Papers/arxiv_2502_18611/MinimumIID.lean) | `klDeltaUpper`, `logb_prob_scaledBinomial_le_upper_no_posPart`, `min_iid_scaledBinomial_klBits_no_posPart_upper` |
| Lines 313–319 (second remark & footnote 1) | [`NonIIDPacBayes.lean`](Papers/arxiv_2502_18611/NonIIDPacBayes.lean) | `scaledBinomial_real_Iic_anti`, `oneSidedKLBits`, `min_noniid_scaledBinomial_oneSidedKLBits_chernoff`, `min_noniid_scaledBinomial_oneSidedKLBits_le`, `min_noniid_scaledBinomial_klBits_le_of_le`, `min_dependent_ident_scaledBinomial_klBits_le`, `popRisk`, `empRisk`, `pacBayes_pointMass_empRisk_oneSidedKLBits` |
