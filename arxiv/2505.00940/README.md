# Formalization of *StablePCA: Distributionally Robust Learning of Shared Representations from Multi-Source Data* (`arXiv:2505.00940v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, optimization algorithms, minimax duality, and finite-sample statistical convergence theory in:

> Zhenyu Wang, Molei Liu, Jing Lei, Francis Bach, and Zijian Guo, *"StablePCA: Distributionally Robust Learning of Shared Representations from Multi-Source Data"*, `arXiv:2505.00940v3` (2025).

## Formalization Notes

The notes below record compiled statement and proof discrepancies identified in Zhenyu Wang, Molei Liu, Jing Lei, Francis Bach, and Zijian Guo, *"StablePCA: Distributionally Robust Learning of Shared Representations from Multi-Source Data"*, `arXiv:2505.00940v3` (`main.tex`). Each item below affects a compiled mathematical claim under the paper's standing assumptions and is accompanied by a compiling genuine-carrier counterexample in `Papers/arxiv-2505.00940/StepsizeAndEigenCounterexamples.lean` or `Papers/arxiv-2505.00940/WitnessesAndErrata.lean` together with the amended theorem proved under standard Lean axioms.

### 1. Inverted $\log(d/k)$ Factor in Step-Size Display (Theorem 1, Theorem 7, Appendix B.8)

- **Compiled location**: Section 4.1, Theorem 1 (`main.tex:703–714`), Appendix B.2, Theorem 7 (`main.tex:1984–1992`), and Appendix B.8 (`main.tex:2500–2506`).
- **Source statement**: Theorem 1 specifies
  $$\eta_M = \frac{\eta}{\log L}, \qquad \eta_\omega = \frac{\eta}{k \log(d/k)}, \qquad \eta := \frac{1}{4\hat{\rho}_{\max}} \sqrt{\frac{\log L}{k \log(d/k)}},$$
  and asserts that the output $\widehat{M}_T$ of Algorithm 1 satisfies
  $$\max_{M \in \mathcal{F}^k} \min_{\omega \in \Delta^L} \langle \widehat{\Sigma}(\omega), M \rangle - \min_{\omega \in \Delta^L} \langle \widehat{\Sigma}(\omega), \widehat{M}_T \rangle \le \frac{8 \hat{\rho}_{\max} k \sqrt{k \log(d/k) \log L}}{T}$$
  (with Theorem 7 asserting the same bound for the primal-dual gap).
- **Note**: In Appendix B.8 (`main.tex:2475`), applying the general Mirror-Prox step size gives $\eta = \frac{\sqrt{a b}}{4 k \beta}$. Substituting $a = \log L$ and $b = k \log(d/k)$ (`main.tex:2499`) yields $\sqrt{a b} = \sqrt{k \log(d/k) \log L}$, so $\log(d/k)$ belongs in the numerator of $\eta$, not the denominator. Placing $\log(d/k)$ in the denominator shrinks $\eta$ and $\eta_M$ by a factor of $\log(d/k)$, slowing primal updates by $\log(d/k)$ when $d/k$ is large.
- **Counterexample**: `Papers.arxiv_2505_00940.erratum_thm1_literal_stepsize_counterexample` (`StepsizeAndEigenCounterexamples.lean`) evaluates Algorithm 1 at $L = 2$, $d = 1024$, $k = 1$, $T = 43$ on positive-semidefinite empirical second-moment matrices $\widehat{\Sigma}^{(1)} = \widehat{\Sigma}^{(2)} = \mathrm{Diag}(1, 0, \dots, 0)$ ($\hat{\rho}_{\max} = 1$) under the literal step sizes of `main.tex:707` and proves that both the Fantope optimality gap of $\widehat{M}_{43}$ and the primal-dual gap strictly exceed $\frac{8 \hat{\rho}_{\max} k \sqrt{k \log(d/k) \log L}}{43}$.
- **Formalization**: `stablePcaStepEta`, `stablePcaStepM`, `stablePcaStepOmega`, `stablePca_mirrorProx_saddle_gap` (Theorem 7), and `stablePca_mirrorProx_opt_gap` (Theorem 1) in `MirrorProxStablePCA.lean` use $\eta = \frac{\sqrt{k \log(d/k) \log L}}{4 k \hat{\rho}_{\max}}$, matching $\frac{\sqrt{a b}}{4 k \beta}$, and prove the stated $8 \hat{\rho}_{\max} k \sqrt{k \log(d/k) \log L} / T$ rate (propagated to Theorems 2, 3, 5, 6, and Equation (23) in `StatisticalConvergence.lean`).

### 2. Sub-Gaussian Normalization in Condition 1 and Omitted $\sigma$ Scaling in Lemma 6 and Theorems 2, 3, 5, 6

- **Compiled location**: Section 4.1, Condition 1 (`main.tex:725–733`), Theorem 2 (`main.tex:737–756`), Section 4.2, Theorem 3 (`main.tex:764–783`), Section 5, Theorem 5 (`main.tex:875–883`) and Equation (23) (`main.tex:886–895`), Appendix A.2.3, Theorem 6 (`main.tex:1327–1335`), and Appendices B.3 and C.5, Lemma 6 (`main.tex:2015–2038, 3132–3158`).
- **Source statement**:
  1. Condition 1 defines $\sigma := \max_{1 \le l \le L} \sup_{\|u\|_2 = 1} \|\langle X_i^{(l)}, u \rangle\|_{\psi_2} / \|\Sigma^{(l)}\|_{\mathrm{op}}$, normalizing by $\|\Sigma^{(l)}\|_{\mathrm{op}}$ rather than $\|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$, and Lemma 6 (`main.tex:2019, 2022`) states concentration bounds with prefactor $C \sigma^2 \max_l \|\Sigma^{(l)}\|_{\mathrm{op}}$ for a universal constant $C > 0$.
  2. The elementwise display (`main.tex:2029`) and Theorems 2, 3, 5, and 6 (`main.tex:749, 775, 880, 1331`) omit the $\sigma$ factor while stating that $C > 0$ is a universal constant.
- **Note**:
  1. Because $\|\langle X_i^{(l)}, u \rangle\|_{\psi_2}$ is homogeneous of degree $1$ in $X_i^{(l)}$ whereas $\|\Sigma^{(l)}\|_{\mathrm{op}}$ is homogeneous of degree $2$, the literal ratio $\sigma_{\mathrm{lit}}$ scales as $c^{-1}$ under $X_i^{(l)} \mapsto c X_i^{(l)}$. Consequently $\sigma_{\mathrm{lit}}^2 \|\Sigma^{(l)}\|_{\mathrm{op}}$ remains invariant while $\|\widehat{\Sigma}^{(l)} - \Sigma^{(l)}\|_{\mathrm{op}}$ scales as $c^2$, incompatible with any universal constant $C > 0$ in Lemma 6 (cf. Vershynin, *High-Dimensional Probability*, Exercise 4.7.3, cited at `main.tex:3134`, which normalizes by $\|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$).
  2. Under the scale-consistent normalization (unit-projection $\psi_2$-norm bound $\sigma \|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$), the concentration error grows proportionally to $\sigma^2$, so no $\sigma$-independent universal constant $C > 0$ can bound the finite-sample gaps across distributions of arbitrarily large sub-Gaussian scale $\sigma$.
- **Counterexamples**:
  - `Papers.arxiv_2505_00940.erratum_cond1_literal_scaling_counterexample` and `Papers.arxiv_2505_00940.erratum_cond1_literal_scaling_psi2_counterexample` (`WitnessesAndErrata.lean`) refute the existence of a universal constant $C > 0$ for Lemma 6 under the literal $\|\Sigma^{(l)}\|_{\mathrm{op}}$ denominator of Condition 1 (for both `HasSubgaussianMGF` and Orlicz `MemSubgaussianPsi2` / `subgaussianPsi2Norm` formulations) using i.i.d. scaled sparse three-point feature vectors at $L = 2, d = 2, n = 9, t = 3$.
  - `Papers.arxiv_2505_00940.erratum_subgaussian_omitted_sigma_counterexample` (`WitnessesAndErrata.lean`) refutes the existence of a $\sigma$-independent universal constant $C > 0$ in Theorems 2 and 3 on genuine `SubgaussianSourceSamples` models using a two-coordinate product distribution supported on $\{-\frac{\sigma}{\sqrt{6}}, 0, +\frac{\sigma}{\sqrt{6}}\} \times \{-1, +1\}$ with strictly positive-definite covariance $\Sigma^{(l)} = \mathrm{Diag}(2, 1)$ and strictly positive empirical operator norm $\hat{\rho}_{\max} = 1$ on the failure event.
- **Formalization**: `SubgaussianSourceSamples` (`Defs.lean`) normalizes unit projections via uncentered Orlicz `MemSubgaussianPsi2` / `subgaussianPsi2Norm` bounded by $\sigma \|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$, `exists_const_subgaussian_obj_val_diff` (`SubgaussianCovConcentration.lean`) proves Lemma 6 and its elementwise concentration bound with explicit $\sigma^2$, and `exists_const_subgaussian_opt_gap`, `exists_const_subgaussian_proj_opt_gap`, `exists_const_subgaussian_cert_sq_le`, `exists_const_subgaussian_proj_point_conv`, and `exists_const_subgaussian_original_opt_gap_fourth_root` (`StatisticalConvergence.lean`) retain the exact $\sigma^2$, $\sigma^6$, and $\sigma^3$ prefactors (along with the explicit problem-parameter prefactor in Equation (23)).

### 3. Equality Condition in Symmetric von Neumann Trace Inequality (Appendix B.1, Lemma 5)

- **Compiled location**: Appendix B.1, Lemma 5 (`main.tex:1878–1890`).
- **Source statement**: For symmetric matrices $A, B \in \mathbb{R}^{d \times d}$ with nonincreasing eigenvalues $\lambda_1(\cdot) \ge \dots \ge \lambda_d(\cdot)$,
  $$\sum_{j=1}^d \lambda_j(A) \lambda_{d+1-j}(B) \le \mathrm{Tr}(A B) \le \sum_{j=1}^d \lambda_j(A) \lambda_j(B),$$
  followed by the clause *"where equality holds if and only if $A$ and $B$ are simultaneously diagonalizable."*
- **Note**: Simultaneous diagonalizability alone does not characterize equality: equality in the upper bound requires an orthonormal basis that simultaneously diagonalizes $A$ and $B$ with **co-monotone** (both nonincreasing) eigenvalue orderings, whereas anti-monotone ordering attains the lower bound and intermediate permutations for $d \ge 3$ attain neither bound.
- **Counterexample**: `Papers.arxiv_2505_00940.erratum_vonNeumann_trace_eq_comm_counterexample` (`StepsizeAndEigenCounterexamples.lean`) exhibits the commuting diagonal $3 \times 3$ symmetric matrices $A = \mathrm{Diag}(2, 1, 0)$ and $B = \mathrm{Diag}(1, 2, 0)$, which are simultaneously diagonalizable in the standard orthonormal basis yet satisfy strict inequalities $1 < \mathrm{Tr}(A B) = 4 < 5$ in both bounds.
- **Formalization**: `VonNeumannTraceIneq.lean` proves both trace bounds
  (`sum_mul_rev_eigenvalues_le_trace_mul` and `trace_mul_le_sum_mul_eigenvalues`), co-monotone
  attainment (`trace_mul_eq_sum_mul_eigenvalues_of_same_basis`), full co-monotone and
  anti-monotone simultaneous-basis characterizations without eigenvalue separation
  (`trace_mul_eq_sum_mul_eigenvalues_iff` and `sum_mul_rev_eigenvalues_eq_trace_mul_iff`), and
  co-monotone orthogonal rigidity under strict eigenvalue separation
  (`exists_sign_diag_of_trace_mul_eq_of_strictAnti`).

### 4. Converse Nondifferentiability Remark at Eigenvalue Collisions (Appendix C.1)

- **Compiled location**: Appendix C.1, Proof of Lemma 1 (`main.tex:2577–2584`).
- **Source statement**: While the statement of Lemma 1 (`main.tex:1231–1234`) asserts continuity, convexity, and differentiability of $\phi(\omega)$ whenever $\lambda_k(\Sigma(\omega)) > \lambda_{k+1}(\Sigma(\omega))$, the concluding paragraph of its proof (`main.tex:2577–2584`) additionally remarks that whenever $\lambda_k(\Sigma(\omega)) = \lambda_{k+1}(\Sigma(\omega))$, *"the subdifferential of $\phi$ at $\omega$ contains multiple elements, and $\phi$ fails to be differentiable at $\omega$."*
- **Note**: Non-uniqueness of the Fantope maximizer $M \in \arg\max_{M \in \mathcal{F}^k} \langle \Sigma(\omega), M \rangle$ at an eigenvalue collision $\lambda_k(\Sigma(\omega)) = \lambda_{k+1}(\Sigma(\omega))$ does not imply that the image linear functionals $h \mapsto \sum_{l=1}^L h_l \langle \Sigma^{(l)}, M \rangle$ are distinct; when all active maximizers yield the same source inner products, $\partial \phi(\omega)$ is a singleton and $\phi$ remains differentiable.
- **Counterexample**: `Papers.arxiv_2505_00940.erratum_eigenvalue_collision_differentiable_counterexample` (`StepsizeAndEigenCounterexamples.lean`) sets $L = 2, d = 3, k = 1$ with distinct positive-definite source matrices $\Sigma^{(1)} = I_3$ and $\Sigma^{(2)} = 2 I_3$. At every $\omega \in \Delta^2$, $\Sigma(\omega) = (\omega_1 + 2 \omega_2) I_3$ has colliding eigenvalues $\lambda_1(\Sigma(\omega)) = \lambda_2(\Sigma(\omega))$ and multiple distinct Fantope maximizers, yet $\phi(\omega) = \omega_1 + 2 \omega_2$ is Fréchet differentiable everywhere with singleton subdifferential $\{(1, 2)\}$.
- **Formalization**: `convexOn_dualEigenSum` and `continuous_dualEigenSum` (`FantopeTightness.lean`) together with `hasFDerivAt_dualEigenSum_of_eigengap` and `differentiableAt_dualEigenSum_of_isSymm_eigengap` (`DualSubgradient.lean`) prove the forward regularity assertions stated in Lemma 1.

## Source & Attribution

- **Title**: *StablePCA: Distributionally Robust Learning of Shared Representations from Multi-Source Data*
- **Author(s)**: Zhenyu Wang, Molei Liu, Jing Lei, Francis Bach, Zijian Guo
- **Copyright**: Copyright © 2025 Zhenyu Wang, Molei Liu, Jing Lei, Francis Bach, Zijian Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00940 (`arXiv:2505.00940v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (including statement repairs documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers all mathematical definitions, assumptions, propositions, lemmas, theorems, corollaries, and algorithmic convergence guarantees in Sections 1.3–6 and Appendices A–C of `arXiv:2505.00940v3`, including:
  - Classical PCA reconstruction-error vs. explained-variance duality, multi-source distributional uncertainty classes $\mathcal{C}$ and prior-anchored neighborhoods $\mathcal{C}_{\mathcal{H}}$, and worst-case explained variance minimax reductions (Sections 1.3–2.2, Appendix A.1).
  - The $k$-dimensional Fantope relaxation $\mathcal{F}^k$, Ky Fan's variational principle, symmetric von Neumann trace inequalities, matrix negative entropy $\psi_1(M) = \mathrm{Tr}(M \log M)$ ($\frac{1}{2k}$-strong convexity in nuclear norm and exact range $k \log(d/k)$), simplex negative entropy $\psi_2$ ($1$-strong convexity via Pinsker's inequality and exact range $\log L$), closed-form Fantope and softmax mirror updates (Proposition 1), general $\mathcal{O}(T^{-1})$ Mirror-Prox theory (Condition 2, Lemmas 4, 8–11), Algorithm 1, Frobenius rank-$k$ projection optimality, certificate inequality, Theorem 7, and amended Theorem 1 (Sections 3–4.1, Appendices A.4–A.5, B.1–B.2, B.8, C.4, C.6–C.8).
  - Sion minimax duality, dual top-$k$ eigenvalue sum $\phi(\omega)$ continuity, convexity, Danskin differentiability under an eigengap (Lemma 1), explicit subgradients (Lemma 2), dual subgradient mirror descent (Algorithm 2), and Fantope relaxation tightness (Theorem 4) (Section 5, Appendices A.2, B.5, C.1–C.2).
  - Alternative distributionally robust multi-source PCA formulations (SquaredPCA and FairPCA), source-extreme regret equivalence (Lemma 3), shifted-covariance reformulations (Proposition 2), and Algorithm 3 convergence guarantees (Section 6, Appendices A.3, C.3).
  - Multi-source uncentered $\psi_2$-sub-Gaussian empirical covariance concentration via unit-sphere $1/4$-nets and Bernstein-type exponential bounds (Condition 1, Lemma 6), Vu et al.'s Fantope curvature inequality (Lemma 7), nuclear-Frobenius projection discrepancy bounds, repaired finite-sample convergence guarantees (Theorems 2, 3, 5, 6, and Equation (23)), joint intended-domain non-vacuity, and compiling counterexamples for all verified source discrepancies (`## Formalization Notes`).
- **Uncentered $\psi_2$-Orlicz formulation**: Condition 1 (`SubgaussianSourceSamples` in `Defs.lean`) models uncentered $\psi_2$-Orlicz membership and norm (`MemSubgaussianPsi2` / `subgaussianPsi2Norm`) directly via Bochner exponential integrability $\mathbb{E}[\exp((Z/t)^2)] \le 2$ and bridges Mathlib's `ProbabilityTheory.HasSubgaussianMGF` for general (not necessarily zero-mean) multi-source feature projections.
- **Non-theorem empirical content**: Numerical simulation plots, empirical runtime tables comparing Mirror-Prox and SDP solvers, and single-cell RNA-sequencing t-SNE/UMAP data analyses (Sections 2.3, 6 Table 1, Sections 7–8, and Appendix D) are empirical evaluations rather than mathematical theorems and are outside the formalization scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Trace inner product (`Matrix.Norms.Frobenius`), Stiefel/rank-$k$ orthogonal projectors $\mathcal{P}^k$, classical PCA reconstruction/explained-variance duality, uncentered Orlicz `MemSubgaussianPsi2`, and Condition 1 `SubgaussianSourceSamples` (Sections 1.3, 2.1, 4.1). |
| `UncertaintyClass.lean` | Probability simplex $\Delta^L$, mixture uncertainty class $\mathcal{C}$, prior neighborhoods $\mathcal{H}_{\omega_0,\rho}$, and worst-case explained variance equivalences (Section 2.2, Appendix A.1). |
| `Fantope.lean` | Fantope $\mathcal{F}^k$ convexity/compactness, `initFantopeMatrix`, and Ky Fan variational principle on $\mathcal{F}^k$ and $\mathcal{P}^k$ (Sections 3.1–3.2, 5). |
| `OperatorNorms.lean` | Minimax objective `stablePcaMinimaxObj`, `Matrix.spectralNorm` bounds, nuclear-operator Hölder duality, `empiricalCov` via `TauCeti.sampleSecondMoment`, and `projCertificate` (Sections 3–4). |
| `BregmanDiv.lean` | General Bregman divergence, mirror-descent and Bregman-projection definitions, Euclidean projection specialization, three-point identity, projection optimality inequality, and product Mirror-Prox step bounds (Appendices A.4, A.5, C.4, C.7). |
| `BregmanMirrorProx.lean` | Weighted product norms, block Lipschitzness (Lemma 11), minimax and $\varepsilon$-nearly saddle points, and $\mathcal{O}(T^{-1})$ general Mirror-Prox convergence (Condition 2, Lemma 4; Appendices A.5, C.4, C.7–C.8). |
| `SimplexEntropy.lean` | Simplex negative entropy $\psi_2$, KL-Bregman equivalence, Pinsker $1$-strong convexity, $\log L$ KL bound, and closed-form multiplicative-weights update (Example 1, Proposition 1, Lemma 8). |
| `MatrixEntropy.lean` | Matrix negative entropy $\psi_1$, von Neumann/relative entropy bridges, exact Fantope range $k \log(d/k)$, and $(0,\rho_{\max},\rho_{\max},0)$-block smoothness (Lemma 8; Appendices A.4, B.8, C.6). |
| `MatrixEntropyConvexity.lean` | Spectral Hessian lower bound and $\frac{1}{2k}$-strong convexity of $\psi_1$ on $\mathcal{F}^k$ with respect to `Matrix.traceNorm` (Lemma 8; Appendix C.6). |
| `VonNeumannTraceIneq.lean` | Symmetric von Neumann trace bounds, co-monotone and anti-monotone simultaneous-eigenbasis characterizations, and strict-separation rigidity (Lemma 5; Appendix B.1). |
| `FantopeMirrorUpdate.lean` | Unique threshold normalization $\nu$ and closed-form truncated-exponential Fantope mirror update (Proposition 1; Section 3.2, Appendix B.1). |
| `MirrorProxStablePCA.lean` | Rank-$k$ Frobenius projection optimality, Algorithm 1 iterates, certificate bound, exact simplex entropy range $\log L$, Theorem 7, and amended Theorem 1 (Sections 3.2, 4.1, Appendices B.2, B.8). |
| `FantopeTightness.lean` | Dual objective $\phi(\omega)$ convexity/continuity, eigengap maximizer uniqueness, Sion minimax duality, and Fantope tightness (Theorem 4; Section 5, Appendix B.5). |
| `DualSubgradient.lean` | Fréchet differentiability of $\phi(\omega)$ under an eigengap (Lemma 1), explicit subgradients (Lemma 2), and Algorithm 2 mirror-descent convergence (Appendices A.2, C.1–C.2). |
| `AlternativePCA.lean` | Prior-neighborhood minimax duality, SquaredPCA, FairPCA regret equivalence (Lemma 3), shifted-covariance reformulations (Proposition 2), and Algorithm 3 convergence (Section 6, Appendices A.1, A.3, C.3). |
| `SubgaussianCovConcentration.lean` | Unit-sphere $1/4$-net operator-norm reduction and empirical covariance/Fantope concentration under `SubgaussianSourceSamples` (Lemma 6; Section 4.1, Appendices B.3, C.5). |
| `FantopeCurvature.lean` | Vu et al. Lemma 3.1 Fantope curvature inequality (Lemma 7) and nuclear-Frobenius projection discrepancy bound (Section 5, Appendix B.6). |
| `StatisticalConvergence.lean` | Repaired finite-sample guarantees for Theorems 2, 3, 5, 6, and Equation (23) (Sections 4–5, Appendices A.2.3, B.3–B.4, B.6–B.7, C.5). |
| `NonVacuityWitness.lean` | Concrete heterogeneous multi-source Rademacher factor model ($L=2, d=3, k=1, n=8, \sigma=4$) jointly instantiating `SubgaussianSourceSamples`, strict eigengap tightness, and positive-probability statistical bounds. |
| `StepsizeAndEigenCounterexamples.lean` | Genuine-carrier counterexamples for the inverted step-size display, symmetric von Neumann trace equality clause, and eigenvalue-collision nondifferentiability remark. |
| `WitnessesAndErrata.lean` | Genuine-carrier counterexamples for Condition 1 scaling and omitted $\sigma$ scaling, re-exporting `StepsizeAndEigenCounterexamples` (documented in `## Formalization Notes`). |
