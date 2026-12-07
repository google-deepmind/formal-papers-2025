# Tighter PAC-Bayes Risk Certificates

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the theoretical results in:

> Diego García-Pérez, Emilio Parrado-Hernández, and John Shawe-Taylor,
> *"Some theoretical improvements on the tightness of PAC-Bayes risk certificates for neural networks"*,
> [`arXiv:2510.07935v2`](https://arxiv.org/abs/2510.07935) (2025).

## Formalization Notes

The notes below record statement discrepancies and domain/quantifier nuances identified during the Lean 4 formalization of:

- **Authors**: Diego García-Pérez, Emilio Parrado-Hernández, and John Shawe-Taylor
- **Title**: *Some theoretical improvements on the tightness of PAC-Bayes risk certificates for neural networks*
- **Source Version**: `arXiv:2510.07935v2` (`https://arxiv.org/abs/2510.07935`)

All referenced Lean declarations live in `namespace Papers.arxiv_2510_07935`.

---

### 1. Sign of $\nabla_\theta K$ in the Final Step of Appendix B, Equation (11)

- **Source location**: `arXiv:2510.07935v2`, Appendix B, Equation (11) (`\label{eq: maurer objective all}`, `main.tex` lines 296–302).
- **Source Statement**:
  For $f(p, K, q) := \mathrm{kl}(p \Vert q) - K$ and $\xi := \left(\frac{1-p}{1-q} - \frac{p}{q}\right)^{-1}$, line 300 writes:
  $$-\left(\nabla_\theta p \frac{\partial f}{\partial p} + \nabla_\theta K \frac{\partial f}{\partial K}\right) \left(\frac{\partial f}{\partial q}\right)^{-1} = -\xi \left(\nabla_\theta p \left(\log \frac{p}{q} - \log \frac{1-p}{1-q}\right) + \nabla_\theta K\right).$$
- **Formalization Note**:
  Since $\frac{\partial f}{\partial K} = -1$, substituting $\frac{\partial f}{\partial K}$ produces $-\nabla_\theta K$ inside $-\xi(\cdots)$, matching Section 4 Equation (8) (`inputs/sec4.tex` lines 7–9):
  $$-\xi \left(\nabla_\theta p \left(\log \frac{p}{q} - \log \frac{1-p}{1-q}\right) - \nabla_\theta K\right) = \xi \left(\left(\log \frac{1-p}{1-q} - \log \frac{p}{q}\right) \nabla_\theta p + \nabla_\theta K\right).$$
  The literal line-300 right-hand side differs from Equation (8) by $-2\xi \nabla_\theta K$.
- **Lean 4 Counterexample and Amended Statement**:
  In `Papers/arxiv_2510_07935/ImplicitDiff.lean`, we formalize:
  - Section 4 Equation (8) (`hasFDerivAt_binaryKLInvReal_comp`, `hasFDerivAt_maurer_implicit`) and the middle and repaired final equalities of Equation (11) (`hasFDerivAt_maurer_implicit_eq11_middle`, `hasFDerivAt_maurer_implicit_eq11_repaired`),
  - The exact difference `appendix_eq11_literal_rhs_discrepancy` and non-equality `appendix_eq11_literal_rhs_ne_of_ne_zero`,
  - The concrete smooth curve $(p(\theta), K(\theta), q(\theta)) = \left(\frac{1}{4}, \mathrm{kl}\!\left(\frac{1}{4} \,\middle\Vert\, \frac{1}{2} + \theta\right), \frac{1}{2} + \theta\right)$ around $\theta = 0$ (`exists_smooth_curve_refuting_appendix_eq11_literal`), where $q'(0) = 1$ matches Equation (8) while `appendixEq11LiteralFormula` evaluates to $-1 \ne q'(0)$.

---

### 2. Boundary $p = q$ ($K = 0$) in the Implicit Function Theorem Domain of Appendix B

- **Source location**: `arXiv:2510.07935v2`, Appendix B (`\label{appendix: mb reasoning}`, `main.tex` line 281).
- **Source Statement**:
  Line 281 states that $f(p, K, q) := \mathrm{kl}(p \Vert q) - K$ is continuously differentiable and invertible in its domain $\{(p, K, q) : 0 < p \le q < 1, K \ge 0\}$, and applies the Implicit Function Theorem to conclude existence of a continuously differentiable solution $g(p, K)$.
- **Formalization Note**:
  At points on the boundary $p = q$ (equivalently $K = 0$), the $q$-partial derivative vanishes identically:
  $$\left.\frac{\partial f}{\partial q}\right|_{q = p} = \frac{1 - p}{1 - p} - \frac{p}{p} = 0,$$
  so the Implicit Function Theorem invertibility hypothesis fails along $p = q$. Moreover, $K \mapsto \mathrm{kl}^{-1}(p, K)$ behaves as $p + \sqrt{2p(1-p)K} + O(K)$ for $K \to 0^+$ and is not differentiable at $K = 0$. On the open interior $\{(p, K, q) : 0 < p < q < 1\}$ (equivalently $p \in (0, 1), K > 0$), $f$ is $C^\infty$ and $\frac{\partial f}{\partial q} = \frac{q - p}{q(1-q)} > 0$, so Mathlib's `ContDiffAt.implicitFunction` yields $C^\infty$ smoothness and exact derivatives.
- **Lean 4 Formalization**:
  In `Papers/arxiv_2510_07935/ImplicitDiff.lean`:
  - `hasDerivAt_maurerImplicitFun_q_diag` proves $\partial f / \partial q = 0$ at $q = p$,
  - `not_hasDerivAt_binaryKLInvReal_zero` proves that `K ↦ binaryKLInvReal p K` has no finite derivative at $K = 0$ for any $p \in (0, 1)$,
  - `exists_contDiffAt_implicitFunction_maurer` and `contDiffAt_binaryKLInvReal` instantiate `ContDiffAt.implicitFunction` on the open interior $(0, 1) \times (0, \infty)$.

---

### 3. Gradient Weight Ratio $c_K / c_L$ of $f_{\mathrm{rts}}$ vs. Maurer's Bound in Section 5.1

- **Source location**: `arXiv:2510.07935v2`, Section 5.1 (`inputs/sec5.tex` line 54).
- **Source Statement**:
  When expressing the gradient of a bound as $c_L \nabla \hat{L}_S^{xe} + c_K \nabla K$, Section 5.1 states that $f_{\mathrm{pbq}}$ overestimates the ratio $c_K / c_L$ in Maurer's bound while $f_{\mathrm{rts}}$ underestimates it.
- **Formalization Note**:
  - For $f_{\mathrm{pbq}}$, the inequality $c_K^{\mathrm{mb}} / c_L^{\mathrm{mb}} < c_K^{\mathrm{pbq}} / c_L^{\mathrm{pbq}}$ holds **universally** for all $0 < p < q < 1$ with $K = \mathrm{kl}(p \Vert q)$.
  - For $f_{\mathrm{rts}}$, underestimation $c_K^{\mathrm{rts}} / c_L^{\mathrm{rts}} < c_K^{\mathrm{mb}} / c_L^{\mathrm{mb}}$ holds in small-error regimes (for instance $p = 1/100, q = 1/2$), which motivates the paper's MNIST discussion, **but reverses in moderate-error regimes** (for instance at $p = 1/4, q = 1/2$, where $c_K^{\mathrm{mb}} / c_L^{\mathrm{mb}} = (\log 3)^{-1} < 1 < c_K^{\mathrm{rts}} / c_L^{\mathrm{rts}}$).
- **Lean 4 Formalization**:
  In `Papers/arxiv_2510_07935/Optimization.lean`:
  - `maurerGradientRatio_lt_pbqGradientRatio` proves $c_K^{\mathrm{mb}}/c_L^{\mathrm{mb}} < c_K^{\mathrm{pbq}}/c_L^{\mathrm{pbq}}$ unconditionally for all $0 < p < q < 1$,
  - `exists_params_rtsGradientRatio_lt_maurer_lt_pbq` exhibits the small-error regime ($p = 1/100, q = 1/2$),
  - `exists_params_maurerGradientRatio_lt_rts` witnesses the reversal $c_K^{\mathrm{mb}}/c_L^{\mathrm{mb}} < c_K^{\mathrm{rts}}/c_L^{\mathrm{rts}}$ at $p = 1/4, q = 1/2$.

---

### 4. Exact $< 1/4$ Threshold in PBQ vs. Classic Pinsker (Section 2.1.2)

- **Source location**: `arXiv:2510.07935v2`, Section 2.1.2 (`inputs/sec2_1.tex` line 21).
- **Source Statement**:
  The prose notes that for `refinedPinskerBound` (PBQ) to improve upon `classicPinskerBound` (CP), the true risk $L(Q)$ should be $< 1/4$.
- **Formalization Note**:
  For $p \ge 0$ and $K > 0$, the exact algebraic equivalence is $\mathrm{PBQ}(p, K) < \mathrm{CP}(p, K) \iff \mathrm{PBQ}(p, K) < 1/4$. Because $\mathrm{PBQ}(p, K)$ is an upper bound on $L(Q)$ rather than $L(Q)$ itself, having $L(Q) < 1/4$ does not alone force $\mathrm{PBQ}(p, K) < \mathrm{CP}(p, K)$ when $K$ is large enough that $\mathrm{PBQ}(p, K) > 1/4$.
- **Lean 4 Formalization**:
  In `Papers/arxiv_2510_07935/Regimes.lean`:
  - `refinedPinskerBound_lt_classicPinskerBound_iff` proves the sharp equivalence $\mathrm{PBQ}(p, K) < \mathrm{CP}(p, K) \iff \mathrm{PBQ}(p, K) < 1/4$,
  - `exists_posteriorRisk_lt_quarter_classicPinsker_lt_pbq` constructs a concrete PAC-Bayes setting where $L(Q) < 1/4$ yet $\mathrm{CP}(p, K) < \mathrm{PBQ}(p, K)$.

## Source & Attribution

- **Title**: *Some theoretical improvements on the tightness of PAC-Bayes risk certificates for neural networks*
- **Authors**: Diego García-Pérez, Emilio Parrado-Hernández, John Shawe-Taylor
- **Copyright**: Copyright © 2025 the authors (retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2510.07935`](https://arxiv.org/abs/2510.07935) (`arXiv:2510.07935v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source preprint is provided under CC BY 4.0 without warranties as set forth in Section 5 of the CC BY 4.0 Legal Code ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2510_07935/`), its umbrella module (`Papers/arxiv_2510_07935.lean`), and the reusable PAC-Bayes-kl foundation (`PaperLib/Probability/PacBayes/BernoulliKL.lean`) constitute an AI-generated Lean 4 formalization adapted from `arXiv:2510.07935v2`, translating and formally proving the definitions, risk bounds, relaxation inequalities, regime partitions, implicit-differentiation objectives, and KL-modulation identities, together with `README.md`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope formalized**:
  - **Canonical foundations**: Reuses `ProbabilityTheory.populationRisk`, `ProbabilityTheory.empiricalRisk`, `InformationTheory.binaryKLDiv`, `InformationTheory.binaryKLUpperInv`, i.i.d. product measure `Measure.pi`, `InformationTheory.klDiv_pi_gaussianReal`, and Mathlib's Implicit Function Theorem (`ContDiffAt.implicitFunction`). The general measurable PAC-Bayes-kl inequality (Maurer 2004) is proved unconditionally in `PaperLib.Probability.PacBayes.BernoulliKL` (`ProbabilityTheory.pacBayes_binaryKL`).
  - **Section 2**: Posterior true/empirical risk functionals (`posteriorRisk`, `empiricalPosteriorRisk`), complexity penalty `pacBayesPenalty`, `binaryKLInv`, Seeger increment inverse `seegerKLInv`, **Theorem 2.1** (Maurer's PAC-Bayes-kl bound, Eq. (1)), and the explicit `kl⁻¹` formulation (Eq. (2) / Appendix B Eq. (10)), with measurable bad-sample event statements and a concrete classification non-vacuity witness.
  - **Section 2.1, Section 3, Figures 1–2, & Appendix A**: Classic Pinsker (Eq. (3)), Refined Pinsker / PBQ (Eq. (4)), Tolstikhin–Seldin (Eq. (5)), **Theorem 3.1** (Tighter Refined Pinsker, TRP, Eq. (6)), and **Theorem 3.2** (Refined Tolstikhin–Seldin, RTS, Eq. (7)), including MVT proofs, closed-form inversions, wired simultaneous risk certificates, the exact `< 1/4` threshold comparison, universal strict dominance (`TRP < PBQ`, `RTS < PBQ`, `RTS < TS`), the three-bound regime reduction (`{CP, TRP, RTS}`), and Figure 1–2 regime witnesses.
  - **Section 4, Section 4.1, Section 4.2, Appendix B, & Section 5**: Implicit differentiation of `kl(p ‖ q) = K` instantiated via `ContDiffAt.implicitFunction` on `0 < p < q < 1` (`C^∞` smoothness of `binaryKLInvReal`, Section 4 Eq. (8), and repaired Appendix B Eq. (11)), boundary `p = q` (`K = 0`) degeneracy analysis, surrogate-loss chain rule (Eq. (9)), Section 5.1.1 linear estimator specialization (`m * p_d`), gradient weight ratios `c_K / c_L` (universal `maurerGradientRatio < pbqGradientRatio` and `rtsGradientRatio` regime separation), KL-modulating coefficient proportionality and local-minimum stationarity, and closed-form KL divergence for diagonal Gaussian neural-network priors/posteriors (`diagGaussianMeasure`, `diagGaussianConstVarMeasure`).
  - **Non-theoretical sections**: Empirical MNIST/CIFAR-10 neural-network training runs, tables, empirical scatter plots, and conclusion discussion prose (`inputs/sec5.tex`, `inputs/sec6.tex`) are outside mathematical theorem scope, while all theoretical structures and formulas appearing there (diagonal Gaussian priors/posteriors, linear accuracy estimator, and `c_K / c_L` comparisons) are formalized.
  - **Source notes**: Four statement nuances/discrepancies (`main.tex:300` sign in Appendix B Eq. (11), `main.tex:281` `p = q` / `K = 0` boundary in IFT, `inputs/sec5.tex:54` `f_rts` gradient ratio claim, and `inputs/sec2_1.tex:21` `< 1/4` threshold phrasing) are formally documented with counterexamples and precise conditions in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Reusable PAC-Bayes-kl foundation | [`../../PaperLib/Probability/PacBayes/BernoulliKL.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/PacBayes/BernoulliKL.lean) | Stirling binomial MGF (`2√n`), exponential KL moment bound, `pacBayes_binaryKL`, `pacBayes_binaryKLInv`, nontriviality witness |
| Section 2 & Section 5 (Gaussian KL) | [`Defs.lean`](Papers/arxiv_2510_07935/Defs.lean) | `posteriorRisk`, `empiricalPosteriorRisk`, `strictMonoOn_binaryKLDiv_right`, `hasDerivAt_binaryKLDiv_right`, `pacBayesPenalty`, `binaryKLInv`, `seegerKLInv`, `diagGaussianMeasure`, `pacBayesPenalty_diagGaussianMeasure` |
| Section 2 (`thm: PAC-Bayes-kl`, `eq: kl-bound`, `eq: second ineq`) & Appendix B (`eq: kl-bound-explicit`) | [`MaurerBound.lean`](Papers/arxiv_2510_07935/MaurerBound.lean) | Simultaneous and fixed-posterior measurable-event PAC-Bayes-kl and `kl⁻¹` theorems (`pac_bayes_kl_bound`, `pac_bayes_klInv_bound`) and nontriviality witness |
| Section 2.1, Section 3 (`thm: TRP ineq`, `thm: rts`), & Appendix A | [`Relaxations.lean`](Papers/arxiv_2510_07935/Relaxations.lean) | Theorems 3.1–3.2 (`trpLowerBound_le_binaryKLDiv`, `rtsLowerBound_le_binaryKLDiv`), Classic Pinsker, PBQ, and TS bounds, algebraic inversion equivalences, `binaryKLInv_le_*` |
| Section 2.1, Section 3, & Figures 1–2 | [`Regimes.lean`](Papers/arxiv_2510_07935/Regimes.lean) | Simultaneous relaxed PAC-Bayes certificates, `< 1/4` equivalence and counterexample, `TRP < PBQ`, `RTS < PBQ`, `RTS < TS`, three-bound cover (`{CP, TRP, RTS}`), Figure 1–2 ordering and regime witnesses |
| Section 4 (`eq: maurer objective`) & Appendix B (`appendix: mb reasoning`, `eq: maurer objective all`) | [`ImplicitDiff.lean`](Papers/arxiv_2510_07935/ImplicitDiff.lean) | `ContDiffAt.implicitFunction` instantiation (`exists_contDiffAt_implicitFunction_maurer`, `contDiffAt_binaryKLInvReal`), Eq. (8) for `binaryKLInvReal`, boundary `p = q` / `K = 0` degeneracy, Eq. (11) sign discrepancy and repair |
| Sections 4.1, 4.2, & 5.1 (`eq: maurer acc objective`, `subsect: kl mod method`, `subsection: optim4acc`) | [`Optimization.lean`](Papers/arxiv_2510_07935/Optimization.lean) | Surrogate chain rule Eq. (9) and linear estimator on `binaryKLInvReal`, universal `maurerGradientRatio < pbqGradientRatio`, `rtsGradientRatio` regime separation, KL-modulation proportionality and `IsLocalMin` stationarity |
| Umbrella export | [`../arxiv-2510.07935.lean`](Papers/arxiv_2510_07935/) | Re-exports all six paper modules |
| Statement discrepancies | `## Formalization Notes` | Formalized discrepancies and nuances in `main.tex:300`, `main.tex:281`, `inputs/sec5.tex:54`, and `inputs/sec2_1.tex:21` |
