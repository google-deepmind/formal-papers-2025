# Boundedness and norm of certain $p$-adic Hardy--Littlewood--Pólya-type operators (`arXiv:2505.09335v7`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianjun Jin and Huabing Li's preprint *"Boundedness and norm of certain $p$-adic Hardy-Littlewood-Pólya-type operators"* (`arXiv:2505.09335v7`, source `HLP-p-adic.tex`, 2025-11-21), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Discrete HLP theorem subscript (Section 1, `HLP-p-adic.tex` lines 122–126)**: The second unnumbered theorem states boundedness on $\ell^q$ and writes $\|\mathcal{H}\|_{l^p \rightarrow l^p}$ in the norm display while the supremum formula right below writes $a \in \ell^q$ and $\|\mathcal{H}a\|_q / \|a\|_q$. Formalized consistently on $\ell^q$ (`hlpSeq_bounded_and_norm`).
- **Boundedness operator definition**: `IsIntegralOpBounded` and `IsHlpBounded` include both a.e. fiberwise integrability of the kernel-against-input integrand and the uniform $L^r$ seminorm bound (in `IntroClassical.lean`, `IsHlpRealBounded` and `IsHlpSeqBounded` similarly require a.e. integrability / summability together with the $L^q$ / $\ell^q$ bound). Since $\{0\} \subset \mathbb{Q}_p$ has Haar measure zero, `hlpOp` and `weightedPadicMeasure` live directly on `ℚ_[p]`, matching $L^q_\theta(\mathbb{Q}_p^*)$ and $L^\infty(\mathbb{Q}_p^*)$ isometrically.
- **Minor typographical slips in proofs (fixed silently in the formal proofs)**:
  - Section 2 (`HLP-p-adic.tex` lines 444 and 499): proof of Lemma 2.8 writes $f_\varepsilon^{[1]}$ instead of $f_\varepsilon^{[2]}$ in two conclusions.
  - Section 3.1 (`HLP-p-adic.tex` line 521): display (3.4) prints $-\frac{\beta+1}{p}$ instead of $-\frac{\beta+1}{r}$ (and lines 555–560, 582 drop $|\cdot|_p$ on factors $x^{A}$, $x^{Aq'}$).
  - Section 3.2 (`HLP-p-adic.tex` line 665): in $\mathbf{C}_4$, the $\mu/t$ term ($\frac{\mu}{t}r$ in the first denominator and $\frac{\mu}{t}$ in the second denominator) is extraneous in both denominators (the $y$-integral in $\mathbf{I}_4$ has $y$-exponent $\frac{\nu}{t}r + rD + \beta$ and kernel exponent $\frac{\lambda}{t}r$), and the second denominator omits $+1$ in the exponent; the exact value of $\mathbf{I}_4$ uses $p^{\frac{\nu}{t}r + rD + \beta + 1} - 1$ and $p^{r(\lambda-\nu)/t - rD - \beta - 1} - 1$.
  - Section 4.2 (`HLP-p-adic.tex` line 816): prints $\mathbf{C}_8 \|f\|_{q,\alpha}$ instead of $\mathbf{C}_8^{1/q'} \|f\|_{q,\alpha}$; formalized with the exact Hölder exponent `1 / q'` in `hlpOpNorm_Lq_to_Linf_le`.
  - Section 7 (`HLP-p-adic.tex` lines 929 and 939): $\mathcal{I}_1(x)$ and $\mathcal{I}_2(y)$ drop the Haar factor $(1 - p^{-1})$ from Lemma 2.5 (`hlp_unbounded_L1_of_one_lt`, `hlp_unbounded_Linf_left`, and `hlp_unbounded_Linf_to_L1` retain the exact constant).
  - Section 7 (`HLP-p-adic.tex` lines 941–943): for $1 < r < q = \infty$, the preprint invokes an adjoint reduction analogous to Remark 7.1; in `hlp_unbounded_Linf_left`, unboundedness is proved directly across all $1 \le r < \infty$ by testing the nonzero constant function `fun _ ↦ 1` $\in L^\infty$ (and verifying both a.e. divergence when the kernel slice fails to converge and failure of $L^r_\beta$ membership of $|y|_p^{\mu+\nu+1-\lambda}$ via `not_memLp_norm_rpow`).

Source checked: Jianjun Jin and Huabing Li, *"Boundedness and norm of certain $p$-adic Hardy-Littlewood-Pólya-type operators"*, `HLP-p-adic.tex` (`arXiv:2505.09335v7`, version dated 2025-11-21).

### 1. Theorem 1.8 ($L^\infty \to L^\infty$ Boundedness and Operator Norm)

- **Source location**: `HLP-p-adic.tex`, Section 1 (Theorem 1.8, lines 260–278) and Section 6 (Proof of Theorem 1.8, lines 889–917).
- **Note**: The preprint asserts that $H_{\lambda, \mu, \nu}$ is bounded on $L^\infty(\mathbb{Q}_p^*)$ if and only if
  $$\lambda = \mu + \nu + 1, \qquad 0 < \nu + 1 < \lambda \qquad (\text{equivalently } 0 < \mu < \lambda),$$
  and that when bounded, its operator norm is
  $$\|H_{\lambda, \mu, \nu}\|_{L^\infty \to L^\infty} = (1 - p^{-1})\left[1 + \frac{1}{p^{\nu + 1} - 1} + \frac{1}{p^{\lambda - \nu - 1} - 1}\right].$$
- **Cause of the discrepancy**: In Section 6 (lines 891–892), Lemma 2.3 characterizes $L^\infty \to L^\infty$ boundedness of an integral operator $Tf(y) = \int_{\mathbb{Q}_p^*} K(x, y) f(x)\,dx$ by $\sup_{y \in \mathbb{Q}_p^*} \int_{\mathbb{Q}_p^*} K(x, y)\,dx < \infty$ (integration over $dx$ with supremum over $y$), with operator norm equal to that supremum. Line 892 instead integrates the kernel over $dy$ with supremum over $x$:
  $$\sup_{x \in \mathbb{Q}_p^*} \int_{\mathbb{Q}_p^*} \frac{|x|_p^\mu |y|_p^\nu}{\max\{|x|_p, |y|_p\}^\lambda}\,dy < \infty,$$
  which swaps the roles of $\mu$ and $\nu$ in both the convergence conditions ($\nu + 1 > 0, \lambda - \nu - 1 > 0$ instead of $\mu + 1 > 0, \lambda - \mu - 1 > 0$) and the norm formula ($C_p(\nu, \lambda)$ instead of $C_p(\mu, \lambda)$).
- **Amended statement (`EndPointKernels.lean`)**: Under `padicHaar` and the kernel `hlpKernel`, $H_{\lambda, \mu, \nu}$ is bounded from $L^\infty$ to $L^\infty$ if and only if
  $$\lambda = \mu + \nu + 1, \qquad 0 < \nu < \lambda \qquad (\text{equivalently } -1 < \mu < \lambda - 1),$$
  and when bounded, its exact operator norm is
  $$\|H_{\lambda, \mu, \nu}\|_{L^\infty \to L^\infty} = (1 - p^{-1})\left[1 + \frac{1}{p^{\mu + 1} - 1} + \frac{1}{p^{\lambda - \mu - 1} - 1}\right] = C_p(\mu, \lambda).$$
  See `hlp_bounded_Linf_to_Linf_iff`, `hlp_bounded_Linf_to_Linf_iff_mu`, `hlpOpNorm_Linf_to_Linf_eq`, and `hlpOpNorm_Linf_to_Linf_eq_explicit` in [EndPointKernels.lean](Papers/arxiv_2505_09335/EndPointKernels.lean).
- **Lean counterexamples (`EndPointKernels.lean`)**: For every prime $p$ (`[Fact p.Prime]`), all three discrepancies are established by explicit parameter triples:
  1. `th5_counterexample_unbounded`: at $(\lambda, \mu, \nu) = (3/2, 1, -1/2)$, all printed boundedness conditions ($\lambda = \mu + \nu + 1$, $0 < \nu + 1 < \lambda$, $0 < \mu < \lambda$) hold, yet $H_{3/2, 1, -1/2}$ is unbounded on $L^\infty(\mathbb{Q}_p^*)$ (the kernel fails to be $dx$-integrable at large $|x|_p$).
  2. `th5_counterexample_bounded_nonpos_mu`: at $(\lambda, \mu, \nu) = (3/2, -1/2, 1)$, both $0 < \mu < \lambda$ and $0 < \nu + 1 < \lambda$ fail, yet $H_{3/2, -1/2, 1}$ is bounded on $L^\infty(\mathbb{Q}_p^*)$.
  3. `th5_counterexample_norm_mismatch`: at $(\lambda, \mu, \nu) = (4, 1, 2)$, the operator is bounded on $L^\infty(\mathbb{Q}_p^*)$ and satisfies both the printed and amended conditions, yet $\|H_{4, 1, 2}\|_{L^\infty \to L^\infty} = C_p(1, 4) \ne C_p(2, 4)$.

## Source & Attribution

- **Title**: *Boundedness and norm of certain p-adic Hardy-Littlewood-Pólya-type operators*
- **Author(s)**: Jianjun Jin, Huabing Li
- **Copyright**: Copyright © 2025 Jianjun Jin, Huabing Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09335 (`arXiv:2505.09335v7`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable results across Sections 1–7 of `HLP-p-adic.tex` are proved unconditionally under standard Lean axioms. One theorem in the preprint (Theorem 1.8, $L^\infty \to L^\infty$ boundedness and norm) contains a parameter-range and norm-formula discrepancy stemming from an integration-variable swap when applying Lemma 2.3; we formalize the sharp amended theorem together with prime-uniform counterexamples to the printed bounds and norm formula in [EndPointKernels.lean](Papers/arxiv_2505_09335/EndPointKernels.lean) and document it in `## Formalization Notes`.

## Mathematical Overview

For a prime $p$, let $\mathbb{Q}_p$ carry its additive Haar measure $dx$ normalized so that $\int_{\mathbb{Z}_p} dx = 1$, and let $\mathbb{Q}_p^* = \mathbb{Q}_p \setminus \{0\}$ (which has full measure since $\{0\}$ is Haar-null). For real parameters $\lambda, \mu, \nu$, the $p$-adic Hardy--Littlewood--Pólya-type operator $H_{\lambda,\mu,\nu}$ acts on measurable functions $f : \mathbb{Q}_p^* \to \mathbb{R}$ by

$$H_{\lambda,\mu,\nu} f(y) = \int_{\mathbb{Q}_p^*} \frac{|x|_p^\mu |y|_p^\nu}{\max\{|x|_p, |y|_p\}^\lambda} f(x)\,dx.$$

Between power-weighted spaces $L^q_\alpha(\mathbb{Q}_p^*)$ (measure $|x|_p^\alpha dx$ for $1 \le q < \infty$) and $L^r_\beta(\mathbb{Q}_p^*)$ (or unweighted $L^\infty$):

- **Boundedness ($1 \le q \le r < \infty$)**: $H_{\lambda,\mu,\nu} : L^q_\alpha \to L^r_\beta$ is bounded if and only if $\lambda = \mu + \nu + 1 + (\beta + 1)/r - (\alpha + 1)/q$ and $-r\nu < \beta + 1 < r(\lambda - \nu)$ (equivalently $q(\mu + 1 - \lambda) < \alpha + 1 < q(\mu + 1)$).
- **$L^1_\alpha \to L^\infty$**: bounded if and only if $\lambda = \mu + \nu - \alpha$ and $\mu - \lambda \le \alpha \le \mu$ (equivalently $0 \le \nu \le \lambda$).
- **$L^q_\alpha \to L^\infty$ ($1 < q < \infty$)**: bounded if and only if $\lambda = \mu + \nu + 1 - (\alpha + 1)/q$ and $q(\mu + 1 - \lambda) < \alpha + 1 < q(\mu + 1)$ (equivalently $0 < \nu < \lambda$).
- **Sharp norm for $q = r \in [1, \infty)$**: when bounded from $L^q_\alpha$ to $L^q_\beta$,
  $$\|H_{\lambda,\mu,\nu}\|_{L^q_\alpha \to L^q_\beta} = (1 - p^{-1})\left[1 + \frac{1}{p^{\mu + 1 - (\alpha + 1)/q} - 1} + \frac{1}{p^{\nu + (\beta + 1)/q} - 1}\right].$$
- **Repaired $L^\infty \to L^\infty$ boundedness and norm**: $H_{\lambda,\mu,\nu}$ is bounded on $L^\infty$ if and only if $\lambda = \mu + \nu + 1$ and $0 < \nu < \lambda$ (equivalently $-1 < \mu < \lambda - 1$), with exact operator norm
  $$\|H_{\lambda,\mu,\nu}\|_{L^\infty \to L^\infty} = (1 - p^{-1})\left[1 + \frac{1}{p^{\mu + 1} - 1} + \frac{1}{p^{\lambda - \mu - 1} - 1}\right].$$
- **Unboundedness ($1 \le r < q \le \infty$)**: $H_{\lambda,\mu,\nu}$ is never bounded from $L^q_\alpha$ to $L^r_\beta$ (nor from $L^\infty$ to $L^r_\beta$, nor from $L^q_\alpha$ to $L^1_\beta$ for $q > 1$).

## Section-to-Module Mapping

| Source Section / Item | Formalization Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1: Haar & weighted $L^q_\theta$, $H_{\lambda,\mu,\nu}$ | [Defs.lean](Papers/arxiv_2505_09335/Defs.lean) | `padicHaar`, `weightedPadicMeasure`, `hlpKernel`, `integralOp`, `IsIntegralOpBounded`, `integralOpNorm`, `hlpOp`, `IsHlpBounded`, `hlpOpNorm`, `hlpParamCond` |
| Section 1: Classical continuous & discrete HLP theorems | [IntroClassical.lean](Papers/arxiv_2505_09335/IntroClassical.lean) | `hlpRealOp`, `hlpReal_bilinear_le`, `hlpReal_norm_le`, `hlpReal_bounded_and_norm`, `hlpSeqOp`, `hlpSeq_norm_le`, `hlpSeq_bounded_and_norm` |
| Section 1 ($B_\gamma$, $S_\gamma$) & Section 2 (Lemma 2.5, Lemma 2.7) | [KernelIntegrals.lean](Papers/arxiv_2505_09335/KernelIntegrals.lean) | `padicBall`, `padicSphere`, `padicHaar_padicBall`, `padicHaar_padicSphere`, `padicHaar_map_mulLeft`, `hlpKernelConst`, `integrable_hlpKernel_left_iff`, `integral_hlpKernel_left`, `lemma_sup_hlpKernel` |
| Section 2 (Lemma 2.1, Lemma 2.3), Section 4.1 (Theorem 1.4), Section 6 (repaired Theorem 1.8) | [EndPointKernels.lean](Papers/arxiv_2505_09335/EndPointKernels.lean) | `integralOp_bounded_L1_iff`, `integralOpNorm_L1_eq`, `integralOp_bounded_Linf_iff`, `integralOpNorm_Linf_eq`, `hlp_L1_to_Linf_necessity`, `hlp_bounded_L1_to_Linf_iff`, `hlp_bounded_Linf_to_Linf_iff`, `hlpOpNorm_Linf_to_Linf_eq`, `hlpOpNorm_Linf_to_Linf_eq_explicit`, `th5_counterexample_*` |
| Section 2 (Lemma 2.8) & Section 3 (Theorem 1.3) | [Boundedness.lean](Papers/arxiv_2505_09335/Boundedness.lean) | `hlp_bounded_necessity`, `hlp_caseI_bound`, `hlp_caseI_bounded`, `hlp_caseII_bounded`, `hlp_bounded_iff`, `hlp_bounded_iff_alpha` |
| Section 4.2 (Theorem 1.5), Section 5 (Theorem 1.6 + Remark 1.7), Section 7 ($1 \le r < q \le \infty$), Witnesses | [SharpNormAndUnbounded.lean](Papers/arxiv_2505_09335/SharpNormAndUnbounded.lean) | `hlp_bounded_Lq_to_Linf_iff`, `hlpOpNorm_Lq_to_Linf_le`, `hlpOpNorm_same_exp_eq`, `hlpOpNorm_fu_special_case`, `hlp_unbounded_L1_of_one_lt`, `hlp_unbounded_of_lt`, `witness_th1_p2`..`witness_th5_p2` |
