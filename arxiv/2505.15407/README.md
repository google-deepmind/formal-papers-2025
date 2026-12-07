# Efficient Differentiable Approximation of Generalized Low-Rank Regularization (`arXiv:2505.15407v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies in the compiled source `arxiv.tex` (`arXiv:2505.15407v1`) identified during formalization, together with the Lean 4 counterexamples in [Errata.lean](Papers/arxiv_2505_15407/Errata.lean) and the amended theorems in [DeterministicApprox.lean](Papers/arxiv_2505_15407/DeterministicApprox.lean) and [Convergence.lean](Papers/arxiv_2505_15407/Convergence.lean).

---

### 1. Appendix Theorem 5 (`the:conv_root`) — Equality vs. Upper Bound and Positive Semidefiniteness

- **Source location**: `arxiv.tex`, Appendix, Theorem 5 (`the:conv_root`, lines 1021–1026; see also Section 3.2.1, Proposition 2 `prop:droot`, lines 318–325, and Appendix, Corollary 2 `coro:convg_root`, lines 1028–1050) in `arXiv:2505.15407v1`.
- **Original statement**: For $\mathbf{S} \in \mathbb{R}^{m \times m}$, let $\mathbf{X}_k$ be the $k$-th step approximation of $\mathbf{S}^{1/2}$ computed by Lines 1–6 of Algorithm 3 (coupled Newton–Schulz iteration initialized at $\mathbf{Y}_0 = \|\mathbf{S}\|_{\mathrm{F}}^{-1}\mathbf{S}$ and $\mathbf{Z}_0 = \mathbf{I}$). Appendix Theorem 5 states that there exists $C > 0$ such that
  $$\|\mathbf{X}_k - \mathbf{S}^{1/2}\| = C \cdot 2^{-k},$$
  without assuming $\mathbf{S} \succeq 0$.
- **Note**:
  1. *Literal norm equality vs. upper bound*: Even when $\mathbf{S} \succ 0$ is positive definite, the operator-norm error $\|\mathbf{X}_k - \mathbf{S}^{1/2}\|$ need not equal $C \cdot 2^{-k}$ for a constant $C > 0$. On $\mathbf{S} = \mathbf{I}_1 \in \mathbb{R}^{1 \times 1}$, $\|\mathbf{S}\|_{\mathrm{F}} = 1$, so $\mathbf{Y}_0 = \mathbf{Z}_0 = \mathbf{I}_1$ is a fixed point of the Newton–Schulz recurrence and $\mathbf{X}_k = \mathbf{I}_1 = \mathbf{S}^{1/2}$ for all $k \ge 0$. Thus $\|\mathbf{X}_k - \mathbf{S}^{1/2}\| = 0$ for all $k$, contradicting $\|\mathbf{X}_k - \mathbf{S}^{1/2}\| = C \cdot 2^{-k}$ for any $C > 0$ (and more generally the coupled iteration converges quadratically at rate $O(q^{2^k})$, bounded above by $C \cdot 2^{-k}$). The same equality sign appears in line 1039 of the proof of Corollary 2 (`coro:convg_root`).
  2. *Positive semidefiniteness assumption*: Without $\mathbf{S} \succeq 0$, the coupled iteration need not converge to a real square root. On the symmetric matrix $\mathbf{S} = -\mathbf{I}_1 \in \mathbb{R}^{1 \times 1}$, $\|\mathbf{S}\|_{\mathrm{F}} = 1$, $\mathbf{Y}_0 = -\mathbf{I}_1$, and $\mathbf{Z}_0 = \mathbf{I}_1$; induction on $k$ shows $(\mathbf{Y}_k)_{0,0} \le -1$ and $(\mathbf{Z}_k)_{0,0} \ge 1$ for all $k \ge 0$, whereas the real functional-calculus principal square root satisfies $\mathbf{S}^{1/2} = 0$ (and $-\mathbf{I}_1$ has no real square root), so $\|\mathbf{X}_k - \mathbf{S}^{1/2}\| \ge 1$ for every $k \ge 0$.
- **Lean counterexamples**: [`erratum_the_conv_root_equality`](Papers/arxiv_2505_15407/Errata.lean) (witnessing `S = (1 : Matrix (Fin 1) (Fin 1) ℝ)`) and [`erratum_the_conv_root_non_psd`](Papers/arxiv_2505_15407/Errata.lean) (witnessing `S = (-1 : Matrix (Fin 1) (Fin 1) ℝ)`).
- **Amended theorems**: [`prop_droot`](Papers/arxiv_2505_15407/DeterministicApprox.lean), [`the_conv_root`](Papers/arxiv_2505_15407/DeterministicApprox.lean), [`the_conv_root_pow`](Papers/arxiv_2505_15407/DeterministicApprox.lean), [`coro_convg_root`](Papers/arxiv_2505_15407/DeterministicApprox.lean), and [`coro_convg_root_pow`](Papers/arxiv_2505_15407/DeterministicApprox.lean), assuming `S.PosSemidef` and proving `‖approxSqrt S k - CFC.sqrt S‖ ≤ C * (1 / 2 : ℝ) ^ k`.

---

### 2. Theorem 4 / Appendix Theorem 6 (`the:main_convg`) — Bias Sign in the Concentration Denominator

- **Source location**: `arxiv.tex`, Section 3.3, Theorem 4 (`the:main_convg`, lines 549–558) and Appendix, Theorem 6 (lines 1089–1153), in `arXiv:2505.15407v1`.
- **Original statement**: For any $\epsilon > 0$,
  $$\Pr\!\left(\frac{|X - \sum_i \sigma_i^p|}{\sum_i \sigma_i^p} \le \epsilon\right) \ge 1 - \frac{2 C(k_1, k_2)^2 \|\mathbf{S}\|_{2p}^{2p}}{N \left(\sum_i \sigma_i^p (\epsilon + E(k_1, k_2))\right)^2}.$$
- **Note**: In lines 1141–1149, the normalized bias bound $|\mathbb{E}[X] - \sum_i \sigma_i^p| / \sum_i \sigma_i^p \le E(k_1, k_2)$ implies
  $$\frac{|X - \mathbb{E}[X]|}{\sum_i \sigma_i^p} \le \frac{|X - \sum_i \sigma_i^p|}{\sum_i \sigma_i^p} + E(k_1, k_2).$$
  Consequently, when $\epsilon > E(k_1, k_2)$, the failure event $\{|X - \sum_i \sigma_i^p| / \sum_i \sigma_i^p \ge \epsilon\}$ is contained in $\{|X - \mathbb{E}[X]| / \sum_i \sigma_i^p \ge \epsilon - E(k_1, k_2)\}$, so Chebyshev's inequality yields $\epsilon - E(k_1, k_2)$ rather than $\epsilon + E(k_1, k_2)$ in the denominator (and requires $\mathbf{S} \ne 0$ so that $\sum_i \sigma_i^p > 0$). When $0 < \epsilon \le E(k_1, k_2)$, the stated bound with $(\epsilon + E(k_1, k_2))^2$ fails: on $\mathbf{S} = \mathbf{I}_1 \in \mathbb{R}^{1 \times 1}$ with $p = 1$, step size $\alpha = 1/2$, $k_1 = k_2 = 0$, and $\epsilon = 1/4$, the estimator $X = \frac{1}{N}\sum_{j=1}^N \frac{1}{2} g_j^2$ has $\mathbb{E}[X] = 1/2$ and $\mathrm{Var}[X] = 1/(2N)$, so $\Pr(|X - 1| \le 1/4) \le 8/N \to 0$ as $N \to \infty$, whereas $1 - \frac{2 C_0^2}{N(1/4 + E_0)^2} \to 1$ for any $C_0 \in \mathbb{R}$ and $E_0 \ge 0$.
- **Lean counterexample**: [`erratum_the_main_convg`](Papers/arxiv_2505_15407/Errata.lean).
- **Amended theorems**: [`the_main_convg_of_step`](Papers/arxiv_2505_15407/Convergence.lean) and [`the_main_convg`](Papers/arxiv_2505_15407/Convergence.lean), requiring `S ≠ 0` and `E k₁ k₂ < ε` and replacing `(ε + E k₁ k₂) ^ 2` with `(ε - E k₁ k₂) ^ 2`.

---

### 3. Proposition 8 (`prop:taylor_convg2`) — Absolute Values in $\epsilon'$, Union Bound over $p$, and Bias Sign

- **Source location**: `arxiv.tex`, Appendix, Proposition 8 (`prop:taylor_convg2`, lines 1169–1200) in `arXiv:2505.15407v1`.
- **Original statement**: For $Z = \mathrm{TayLRR}(\mathbf{S}, h, T, k_1, k_2)$ and any $\epsilon > 0$,
  $$\Pr\!\left(\left|\sum_{i=1}^r h(\sigma_i(\mathbf{S})) - Z\right| \le \epsilon'\right) \ge 1 - \frac{2 C(k_1, k_2)^2 \|\mathbf{S}\|_{2p}^{2p}}{N \left(\sum_i \sigma_i^p (\epsilon + E(k_1, k_2))\right)^2},$$
  with $\epsilon' = \epsilon \sum_{i=0}^r \underline{h_T(\sigma_i)} + \sum_{i=1}^r R_T(\sigma_i)$ where $\underline{h_T(\sigma_i)} = \sum_{p=0}^T \frac{h^{(p)}(0)}{p!}\sigma_i^p$.
- **Discrepancies**:
  1. *Signed Taylor remainder and coefficients in $\epsilon'$*: In lines 1195–1197, triangle inequalities require absolute values on $R_T(\sigma_i)$ and $h^{(p)}(0)$. Without them, $\epsilon'$ can be strictly negative: for $h(x) = -x^2$ and $T = 1$ on $\mathbf{S} = \mathbf{I}_1$, one has $h(0) = h'(0) = 0$ and $R_1(1) = -1$, so $\epsilon' = -1 < 0$ and the event $\{|\sum_i h(\sigma_i) - Z| \le \epsilon'\}$ is empty (probability $0$), whereas the stated lower bound approaches $1$ as $N \to \infty$. (Line 1180 also writes $\sum_{i=0}^r$ rather than summing over the $r$ positive singular values $\sigma_1, \dots, \sigma_r$.)
  2. *Union bound over $p \in \{0, \dots, T\}$ and bias sign in the denominator*: The right-hand side leaves the degree index $p$ unbound instead of summing the $(T + 1)$ failure bounds over $p = 0, \dots, T$ via a union bound, and inherits the $(\epsilon + E(k_1, k_2))^2$ denominator from Section 3.3 Theorem 4 / Appendix Theorem 6 (which fails for large $N$ even when $h = \mathrm{id}$ and $T = 1$, where $R_1(1) = 0$ and $h'(0) = 1 > 0$).
- **Lean counterexamples**: [`erratum_prop_taylor_convg2_negative_eps`](Papers/arxiv_2505_15407/Errata.lean) and [`erratum_prop_taylor_convg2_bias_sign`](Papers/arxiv_2505_15407/Errata.lean).
- **Formalized statement**: [`prop_taylor_convg2`](Papers/arxiv_2505_15407/Convergence.lean), requiring `S ≠ 0` and `∀ p ∈ Finset.range (T + 1), E p k₁ k₂ < ε`, taking
  $$\epsilon' = \epsilon \sum_{p=0}^T \frac{|h^{(p)}(0)|}{p!} \sum_{i=1}^r \sigma_i^p + \sum_{i=1}^r |R_T(\sigma_i)|,$$
  and bounding the probability below by
  $$1 - \sum_{p=0}^T \frac{2 C_p(k_1, k_2)^2 \sum_{i=1}^r \sigma_i^{2p}}{N \left(\sum_{i=1}^r \sigma_i^p (\epsilon - E_p(k_1, k_2))\right)^2}.$$

## Source & Attribution

- **Title**: *Efficient Differentiable Approximation of Generalized Low-rank Regularization*
- **Author(s)**: Naiqi Li, Yuqiu Xie, Peiyuan Liu, Tao Dai, Yong Jiang, Shu-Tao Xia
- **Copyright**: Copyright © 2025 Naiqi Li, Yuqiu Xie, Peiyuan Liu, Tao Dai, Yong Jiang, Shu-Tao Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15407 (`arXiv:2505.15407v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Verification Status

All definitions, algorithms, propositions, lemmas, theorems, and corollaries are formalized inside `namespace Papers.arxiv_2505_15407` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem`s or unproven conjecture assumptions.

- **Formalized content**: All mathematical theory in Section 3 (Methodology) and the Appendix (*Proofs of differentiable low-rank regularization* and *Algorithms and proofs of convergence*) of `arXiv:2505.15407v1`, including the coupled Newton–Schulz matrix square-root convergence theory in `PaperLib/NumericalAnalysis/LinearAlgebra/NewtonSchulzSqrt/Basic.lean`.
- **Source statement repairs & counterexamples**: Three mathematical discrepancies in `arXiv:2505.15407v1` (Appendix Theorem 5 `the:conv_root`, Section 3.3 Theorem 4 / Appendix Theorem 6 `the:main_convg`, and Appendix Proposition 8 `prop:taylor_convg2`) are documented in `## Formalization Notes`, proved not holding as written by explicit counterexamples in [Errata.lean](Papers/arxiv_2505_15407/Errata.lean), and proved in sharpened/amended form in [DeterministicApprox.lean](Papers/arxiv_2505_15407/DeterministicApprox.lean) and [Convergence.lean](Papers/arxiv_2505_15407/Convergence.lean).
- **Scope of source content**: Every mathematical definition, algorithm, lemma, proposition, theorem, and corollary in Section 3 and the theoretical Appendix of `arXiv:2505.15407v1` is formalized above. Section 4 (Experimental Results) and the experimental Appendix subsections present empirical image-inpainting, video separation, and DNN denoising experiments and numerical plots with no formal mathematical statements. (For the truncated Laguerre estimator `alg5` / `lagLRREst`, the infinite-series representation `thm:laguerre` is formalized in [StochasticLRR.lean](Papers/arxiv_2505_15407/StochasticLRR.lean); the source paper does not state a separate finite-sample concentration bound for `alg5`.)

## Module & Source Correspondence

| Module | Paper Sections & Labels | Main Declarations |
|:--- |:--- |:--- |
| [PaperLib/NumericalAnalysis/LinearAlgebra/NewtonSchulzSqrt/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/NewtonSchulzSqrt/Basic.lean) | Coupled Newton–Schulz matrix square root prerequisite | `Matrix.entryFrobeniusNorm`, `Matrix.newtonSchulzSqrtApprox`, `Matrix.PosSemidef.l2_opNorm_newtonSchulzSqrtApprox_sub_sqrt_le`, `Matrix.PosSemidef.exists_spectral_newtonSchulzSqrtApprox_sub_le` |
| [DeterministicApprox.lean](Papers/arxiv_2505_15407/DeterministicApprox.lean) | §3.1, §3.2.1 (Proposition 1 `prop:inv`, Proposition 2 `prop:droot`), Appendix (Algorithms 2–3 `alg2`, `alg3`, Theorem 4 `the:conv_inv`, Corollary 1 `coro:convg_inv`, Theorem 5 `the:conv_root`, Corollary 2 `coro:convg_root`) | `singularValue`, `smallestPosSingularValue`, `schattenPowSum`, `generalizedLRR`, `rangeProj`, `approxPinverse`, `approxProject`, `prop_inv`, `the_conv_inv`, `coro_convg_inv`, `approxSqrt`, `approxRoot`, `prop_droot`, `prop_droot_quadratic`, `the_conv_root`, `the_conv_root_pow`, `coro_convg_root`, `coro_convg_root_pow` |
| [Estimators.lean](Papers/arxiv_2505_15407/Estimators.lean) | §3.2.4, §3.3, Appendix (Algorithms 1, 4, 5 `alg1`, `alg4`, `alg5`, Proposition 5 `prop:eq_norm`, Laplace relaxation) | `prop_eq_norm`, `prop_eq_norm_at`, `schattenNormEst`, `exactSchattenNormEst`, `tayLRREst`, `laguerrePoly`, `laguerreCoeff`, `laguerreExpansionCoeff`, `lagLRREst`, `laplacePenalty`, `iteratedDeriv_laplacePenalty_zero` |
| [StochasticLRR.lean](Papers/arxiv_2505_15407/StochasticLRR.lean) | §3.2.2–§3.2.4 (Proposition 3 `prop:drank`, Proposition 4 `prop:dnuclear`, Theorem 1 `the:pnorm`, Theorem 2 `thm:taylor`, Theorem 3 `thm:laguerre`), Appendix (Lemma 1 `lemma:evar`) | `variance_inner_toEuclideanLin_hermitian_stdGaussian`, `lemma_evar`, `lemma_evar_schatten`, `exactSchattenOp_spec`, `prop_drank`, `prop_dnuclear`, `the_pnorm_powSum`, `the_pnorm`, `thm_taylor`, `thm_taylor_tsum`, `thm_laguerre`, `thm_laguerre_tsum` |
| [Convergence.lean](Papers/arxiv_2505_15407/Convergence.lean) | §3.3 (Theorem 4 `the:main_convg`), Appendix (Proposition 6 `prop:main_convg`, Theorem 6 `the:main_convg`, Proposition 7 `prop:taylor`, Proposition 8 `prop:taylor_convg2`) | `stdGaussianSample`, `prop_main_convg_powSum`, `prop_main_convg`, `approxSchattenOp`, `the_main_convg_of_step`, `the_main_convg`, `taylorRemainder`, `prop_taylor`, `prop_taylor_of_contDiff`, `prop_taylor_convg2` |
| [Errata.lean](Papers/arxiv_2505_15407/Errata.lean) | Source statement counterexamples (Appendix Theorem 5 `the:conv_root`, Theorem 4 / Appendix Theorem 6 `the:main_convg`, Proposition 8 `prop:taylor_convg2`) | `erratum_the_conv_root_equality`, `erratum_the_conv_root_non_psd`, `erratum_the_main_convg`, `erratum_prop_taylor_convg2_negative_eps`, `erratum_prop_taylor_convg2_bias_sign` |
| [../arxiv_2505_15407.lean](Papers/arxiv_2505_15407/) | Umbrella module re-exporting all five paper modules | Imports `DeterministicApprox`, `Estimators`, `StochasticLRR`, `Convergence`, `Errata` |
