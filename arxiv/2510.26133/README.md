# Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Polynomial approximation in higher-order weighted Dirichlet spaces* by Li He and Yuanhao Yan (`arXiv:2510.26133`). All definitions, theorems, and proofs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the formalization of Li He and Yuanhao Yan, *Polynomial approximation in higher-order weighted Dirichlet spaces* (`arXiv:2510.26133`, `20251223.tex`), three statement discrepancies were identified and resolved with explicit counterexamples and amended formulations.

### 1. Measure and Order Quantifiers in Theorem 2.3 (Section 2.2)

- **Source statement** (`20251223.tex`, lines 252–258): Theorem 2.3 states that for every $m \in \mathbb{N}$ and every positive finite Borel measure $\mu$ on $\overline{\mathbb{D}}$, there exists $f \in \widehat{\mathcal{H}}_{\mu, m}$ such that $D_{\mu, m}(S_{m,n} f - f) \not\to 0$.
- **Note**:
  1. **Ambient measure**: When $\mu = \sigma$ is normalized Lebesgue measure on $\mathbb{T} \subset \overline{\mathbb{D}}$ (`Complex.unitCircleMeasure`), Parseval's identity $D_{\sigma, m}(g) = \sum_{k=m}^\infty \binom{k}{m} |a_k|^2$ implies $D_{\sigma, m}(S_{m,n} f - f) = \sum_{k=m+n+1}^\infty \binom{k}{m} |a_k|^2 \to 0$ as $n \to \infty$ for every $m \in \mathbb{N}$ and every $f \in \widehat{\mathcal{H}}_{\sigma, m}$. The proof in `20251223.tex` estimates $\|S_{m,n}\|$ specifically on $\widehat{\mathcal{H}}_{1, m}$ (the unit Dirac mass $\delta_1$ on $\mathbb{T}$), which extends by rotation and scaling to $c\,\delta_\zeta$ ($c > 0$, $\zeta \in \mathbb{T}$), rather than to arbitrary measures on $\overline{\mathbb{D}}$.
  2. **Order $m = 0$**: The proof invokes $D_{\sigma, m-1}$ and $\binom{m+n}{m-1}$, which require $m \ge 1$; at $m = 0$ and $\mu = \sigma$, $\widehat{\mathcal{H}}_{\sigma, 0} = H^2(\mathbb{D})$ is the classical Hardy space where Taylor partial sums converge in norm.
  3. **Support on $\mathbb{T}$**: Because the Poisson kernel $P_\mu(z) = \int_{\mathbb{T}} \frac{1 - |z|^2}{|z - \zeta|^2}\, d\mu(\zeta)$ integrates over $\mathbb{T}$, any measure on $\overline{\mathbb{D}}$ with $\mu(\mathbb{T}) = 0$ yields $D_{\mu, m} \equiv 0$.
- **Formalized counterexamples & repair** (`Papers/arxiv-2510.26133/PartialSumDivergence.lean`):
  - Counterexamples: `partialSum_tendsto_unitCircleMeasure_zero` ($m = 0, \mu = \sigma$), `partialSum_tendsto_unitCircleMeasure_all` (all $m \in \mathbb{N}, \mu = \sigma$), and `exists_probMeasure_sphere_forall_partialSum_tendsto`.
  - Repaired divergence theorem: `exists_not_tendsto_partialSum_dirac` (for all $1 \le m$, $\zeta \in \mathbb{T}$, and $0 < c$, there exists $f \in \widehat{\mathcal{H}}_{c\delta_\zeta, m}(\mathbb{D})$ whose shifted Taylor partial sums are unbounded in norm and fail to converge to $f$).

### 2. Boundary Constant Term in Corollary 3.5 (Section 3)

- **Source statement** (`20251223.tex`, lines 439–446): Given $f(z) = \sum_{k=m+1}^\infty a_k z^k \in \widehat{\mathcal{H}}_{\lambda, m+1}$ with local Douglas decomposition $f(z) = a + (z - \lambda) g(z)$ and $g(z) = \sum_{k=0}^\infty b_k z^k \in \mathcal{H}_{\sigma, m}$, defining $g_n(z) := \sum_{k=m}^{n+m} w_{n,k+1} b_k z^k$ and $f_n(z) := (z - \lambda) g_n(z)$, Corollary 3.5 states that $D_{\lambda, m}(f - f_n) \to 0$ as $n \to \infty$.
- **Note**: In the expansion of $D_{\sigma, m-1}^{1/2}(g - g_n)$ on lines 457–458 of `20251223.tex`, the $k = m - 1$ term $b_{m-1} z^{m-1}$ is omitted when passing to the triangle inequality. By Lemma 3.2, $a = \lambda b_0$ and $b_{k-1} = \lambda b_k$ for $1 \le k \le m$, so $b_{m-1} = \overline{\lambda}^m a$ and $|b_{m-1}|^2 \binom{m-1}{m-1} = |a|^2$. Thus $D_{\lambda, m}(f - f_n) = D_{\sigma, m-1}(g - g_n) \to |a|^2$ as $n \to \infty$, which equals $0$ if and only if $a = f^*(\lambda) = 0$ (for example, $f(z) = z^{m+1}$ at $\lambda = 1$ has $a = 1$, giving $\lim_{n \to \infty} D_{\delta_1, m}(f - f_n) = 1 \ne 0$). Note that in Lemma 3.8 and Theorem 3.9, this boundary term cancels against the $- \lambda w_{n,m+1} b_m z^m$ term in $f_n - p_n$, so Theorem 3.9 holds unconditionally as stated.
- **Formalized theorems** (`Papers/arxiv-2510.26133/ModifiedTaylorConvergence.lean`):
  - Exact limit: `tendsto_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly` ($D_{\delta_\zeta, m}(f - f_n) \to \|f^*(\zeta)\|^2$).
  - Vanishing-limit specialization: `tendsto_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_zero` ($D_{\delta_\zeta, m}(f - f_n) \to 0$ when $f^*(\zeta) = 0$).

### 3. Upper Summation Index in Corollary 4.3 (Section 4)

- **Source statement** (`20251223.tex`, lines 767–774): Corollary 4.3 writes
  $$q_n(z) = \sum_{k=m}^{n+m} a_k z^k + \left(\sum_{k=n+m}^{\infty} a_k \lambda^{k-n-m}\right) z^{n+m}.$$
- **Note**: In the statement display, the first sum runs up to $k = n + m$, which double-counts the $a_{n+m} z^{n+m}$ term already present as the $k = n + m$ summand of the second series. Both the proof of Corollary 4.3 (`20251223.tex`, lines 784–801) and its invocation in Theorem 4.5 (line 901) use the upper limit $n + m - 1$:
  $$q_n(z) = \sum_{k=m}^{n+m-1} a_k z^k + \left(\sum_{k=n+m}^{\infty} a_k \lambda^{k-n-m}\right) z^{n+m}.$$
  With the unshifted upper limit $n + m$, taking $f(z) = z^m$, $\lambda = 1$, and $n = 0$ yields $q_{\mathrm{raw}}(z) = 2 z^m$, so $q_{\mathrm{raw}}(1) = 2 \ne 1 = f(1)$ and $D_{\delta_1, m}(f - q_{\mathrm{raw}}) = 1 \ne 0$.
- **Formalized counterexample & repair** (`Papers/arxiv-2510.26133/SinglePointInterpolation.lean`):
  - Counterexample: `rawSinglePointInterpPoly_counterexample`.
  - Repaired convergence theorems: `tendsto_weightedDirichletIntegral_dirac_singlePointQuotientInterpPoly` ($1 \le m$) and `tendsto_weightedDirichletIntegral_dirac_singlePointInterpPoly` ($3 \le m$). Because Mathlib's `tsum` requires unconditional summability (which holds for $3 \le m$, whereas for $m = 1, 2$ the boundary series converges conditionally), `singlePointInterpPoly` requires $3 \le m$, while `singlePointQuotientInterpPoly` holds for all $1 \le m$ via sequential partial-sum convergence (`tendsto_sum_diskTaylorCoeff_add_mul_pow_sphere`).

## Source & Attribution

- **Title**: *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*
- **Author(s)**: Li He, Yuanhao Yan
- **Copyright**: Copyright © 2025 Li He, Yuanhao Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26133 (`arXiv:2510.26133v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sections of `20251223.tex` (`arXiv:2510.26133`) under standard Lean axioms:

1. **Higher-Order Local Douglas Formula & Weighted Dirichlet Spaces** (`PaperLib.Analysis.Complex.WeightedDirichlet.*`, `Papers.arxiv_2510_26133.PartialSumDivergence`):
   - Weighted Dirichlet integrals $D_{\mu, m}(f)$, Poisson integrals $P_\mu(z)$, spaces $\mathcal{H}_{\mu, m}(\mathbb{D})$ and $\widehat{\mathcal{H}}_{\mu, m}(\mathbb{D})$, Hilbert space completeness, Parseval expansion for normalized Lebesgue measure $\sigma$, and oricyclic non-tangential approach regions $\Omega_\lambda(\kappa)$.
   - Full proof of the higher-order local Douglas formula (`localDouglas_char`): for $m \ge 1$ and $\lambda \in \mathbb{T}$, $f \in \mathcal{H}_{\lambda, m}(\mathbb{D})$ if and only if $f(z) = \alpha + (z - \lambda) g(z)$ with $g \in \mathcal{H}_{\sigma, m-1}(\mathbb{D})$, with $D_{\lambda, m}(f) = D_{\sigma, m-1}(g)$ and oricyclic limit $\lim_{z \to \lambda,\, z \in \Omega_\lambda(\kappa)} f(z) = \alpha$ for every $\kappa > 0$.
2. **Failure of Standard Taylor Partial Sums** (`Papers.arxiv_2510_26133.PartialSumDivergence`):
   - Admissibility of shifted Taylor partial sums $S_{m,n} f \in \widehat{\mathcal{H}}_{\zeta, m}(\mathbb{D})$ (`partialSum_mem_zeroWeightedDirichletSpace_dirac`).
   - Explicit polynomial test sequence $f_n(z) = n z^{n+m+1} - (n+1) z^{n+m} + z^m$, exact norm identities, operator-norm blowup $\|S_{m,n}\| \ge \sqrt{n / (6m)} \to \infty$ (`tendsto_norm_partialSumCLM_dirac_atTop`), and Banach--Steinhaus divergence (`exists_not_tendsto_partialSum_dirac`) in $\widehat{\mathcal{H}}_{c\delta_\zeta, m}(\mathbb{D})$ for $m \ge 1$, $c > 0$, and $\zeta \in \mathbb{T}$.
   - Counterexamples (`partialSum_tendsto_unitCircleMeasure_all`, `exists_probMeasure_sphere_forall_partialSum_tendsto`) clarifying the measure and order hypotheses (see `## Formalization Notes`).
3. **Convergence via Weighted Polynomial Modifications** (`Papers.arxiv_2510_26133.ModifiedTaylorConvergence`):
   - Admissible triangular weight arrays $(w_{n,k})_{n \ge 0,\, k \ge m+1}$ (`ModifiedWeightArray`), local Douglas coefficient recurrences (`localDouglas_coeff_recurrence`), modified Taylor polynomials $p_n(z) = \sum_{k=m+1}^{m+n+1} w_{n,k} a_k z^k$ (`modifiedTaylorPoly`), order inclusion $\widehat{\mathcal{H}}_{\zeta, m+1}(\mathbb{D}) \subseteq \widehat{\mathcal{H}}_{\zeta, m}(\mathbb{D})$ (`weightedDirichletIntegral_dirac_pred_le`), local polynomial norm comparison (`weightedDirichletIntegral_dirac_poly_le`), $\mu$-almost-everywhere convergence and uniform domination (`exists_const_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly_le`, `tendsto_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly`), and norm convergence $\lim_{n \to \infty} D_{\mu, m}(f - p_n) = 0$ via dominated convergence (`tendsto_weightedDirichletIntegral_sub_modifiedTaylorPoly`).
4. **Dirac Measure Combinations and Closed-Form Interpolants** (`Papers.arxiv_2510_26133.SinglePointInterpolation`, `Papers.arxiv_2510_26133.DiracInterpolation`):
   - Triangular weight convergence in $\mathcal{H}_{\sigma, m-1}(\mathbb{D})$ and $\widehat{\mathcal{H}}_{\lambda, m}(\mathbb{D})$ (`weightedDirichletIntegral_unitCircleMeasure_modified_tendsto_zero`, `exists_tendsto_weightedDirichletIntegral_dirac`).
   - Closed-form single-point boundary-interpolating polynomial $q_n(z)$ (`singlePointInterpPoly`, `singlePointQuotientInterpPoly`) and norm convergence $D_{\delta_\zeta, m}(f - q_n) \to 0$.
   - Multi-point Dirac norm decomposition (`weightedDirichletIntegral_finiteDiracMeasure_eq`), boundary Taylor partial-sum convergence (`tendsto_sum_diskTaylorCoeff_mul_pow_finiteDiracMeasure`), Vandermonde existence and uniqueness of top-coefficient modifications interpolating $f(\lambda_j)$ for $1 \le j \le s$ (`existsUnique_diracModifiedTaylorPoly_interp`), and inductive Fej\'er-type norm convergence $\lim_{n \to \infty} \|P_{m,n}^\Lambda f - f\|_{\mu, m} = 0$ (`tendsto_weightedDirichletIntegral_finiteDiracMeasure_multiPointInterpPoly`).

## Module Map

- `Papers/arxiv-2510.26133.lean`: Umbrella export module for `Papers.arxiv_2510_26133`.
- `Papers/arxiv-2510.26133/PartialSumDivergence.lean`: Section 2 local Douglas characterization, shifted partial sums, operator-norm blowup, Banach--Steinhaus divergence, and measure/order counterexamples.
- `Papers/arxiv-2510.26133/ModifiedTaylorConvergence.lean`: Section 3 modified Taylor polynomials and dominated convergence theorem for general finite Borel measures on $\mathbb{T}$.
- `Papers/arxiv-2510.26133/SinglePointInterpolation.lean`: Section 4.1 triangular weight convergence and single-point closed-form boundary interpolation.
- `Papers/arxiv-2510.26133/DiracInterpolation.lean`: Section 4.2 multi-point Vandermonde interpolation and inductive Fej\'er-type norm convergence for finite Dirac combinations.
- `## Formalization Notes`: Formalization notes and counterexamples for minor statement discrepancies in `arXiv:2510.26133`.
