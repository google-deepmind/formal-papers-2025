# Federated Structured Sparse PCA for Anomaly Detection in IoT Networks

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the optimization formulations, Riemannian conjugate gradient Stiefel-manifold subproblem solver, nonconvex $\ell_q$ and $\ell_{2,p}$ proximal updates, proximal alternating minimization (PAM) convergence analysis, and anomaly detection evaluation metrics from Chenyi Huang and Xianchao Xiu, *"Federated Structured Sparse PCA for Anomaly Detection in IoT Networks"* (`arXiv:2503.23981v3`).

## Formalization Notes

The notes below record five mathematical discrepancies identified in the compiled LaTeX source `FedSSP.tex` of Chenyi Huang and Xianchao Xiu, *"Federated Structured Sparse PCA for Anomaly Detection in IoT Networks"* (`arXiv:2503.23981v3`), together with compiling Lean counterexamples and amended statements in [`ErrataAndWitnesses.lean`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean), [`PAMAlgorithm.lean`](Papers/arxiv_2503_23981/PAMAlgorithm.lean), [`WSubproblem.lean`](Papers/arxiv_2503_23981/WSubproblem.lean), and [`Model.lean`](Papers/arxiv_2503_23981/Model.lean).

---

### 1. Threshold Exponent in Lemma 2.1 (`FedSSP.tex` line 314, Eq. (18))

- **Compiled Source Statement**: In Lemma 2.1 (Eq. (18)), the threshold function separating the zero and active branches of the scalar $\ell_q$ ($0 \le q < 1$) proximal operator is written as
  $$\kappa(\lambda, q) = (2 - q)\lambda^{\frac{1}{2-q}}(2(1-q))^{\frac{q+1}{q-2}}.$$
- **Note**: Equating the scalar proximal objective $x \mapsto \lambda |x|^q + \frac{1}{2}(x - a)^2$ at $x = 0$ and at the jump value $c(\lambda, q) = (2\lambda(1-q))^{\frac{1}{2-q}}$ gives the stationarity relation $\kappa(\lambda, q) = c(\lambda, q) + \lambda q c(\lambda, q)^{q-1}$, which simplifies to
  $$\kappa(\lambda, q) = (2 - q)\lambda^{\frac{1}{2-q}}(2(1-q))^{\frac{1-q}{q-2}},$$
  with exponent $\frac{1-q}{q-2}$ rather than $\frac{q+1}{q-2}$. For every $\lambda > 0$ and $q \in (0, 1)$, the printed formula produces a strictly smaller threshold value, placing inputs $a$ strictly between the two values into the active branch even though $0$ is the unique global minimizer.
- **Counterexample and formalization**:
  - Counterexample: [`erratum1_threshold_exponent_counterexample`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean) (and [`lemma1_threshold_exponent_witness`](Papers/arxiv_2503_23981/PAMAlgorithm.lean)) at $\lambda = 1$, $q = 1/3$, showing `aPrinted < Optimization.nonconvexLqThreshold 1 (1 / 3)` and `Optimization.nonconvexLqProxSet 1 (1 / 3) aPrinted = {0}`.
  - Amended formulation: `Optimization.nonconvexLqThreshold` and [`lemma1_prox_iff`](Papers/arxiv_2503_23981/PAMAlgorithm.lean).

---

### 2. Non-Uniqueness of Positive Stationary Roots in Lemma 2.1 (`FedSSP.tex` line 315, Eq. (18))

- **Compiled Source Statement**: In Lemma 2.1 (Eq. (18)), the active-branch magnitude $\varpi_q(a)$ for $|a| > \kappa(\lambda, q)$ is specified only by membership
  $$\varpi_q(a) \in \left\{ x \;\middle|\; x - a + \lambda q \operatorname{sgn}(x) x^{q-1} = 0,\; x > 0 \right\}.$$
- **Note**: For $\lambda > 0$, $q \in (0, 1)$, and $a > \kappa(\lambda, q)$, the function $h(x) = x + \lambda q x^{q-1}$ on $(0, \infty)$ is strictly decreasing on $(0, x_*)$ and strictly increasing on $(x_*, \infty)$ around its unique minimum at $x_* = (\lambda q (1 - q))^{\frac{1}{2-q}} < c(\lambda, q)$, with $h(x_*) < \kappa(\lambda, q) < a$. Consequently, the set $\{x > 0 \mid x - a + \lambda q \operatorname{sgn}(x) x^{q-1} = 0\}$ contains two distinct positive roots $0 < x_{\mathrm{lower}} < x_* < c(\lambda, q) < x_{\mathrm{upper}}$. The smaller root $x_{\mathrm{lower}}$ is a local maximizer of the proximal objective and is strictly suboptimal relative to both $0$ and $x_{\mathrm{upper}}$; only the unique upper root $x_{\mathrm{upper}} > c(\lambda, q)$ minimizes the objective.
- **Counterexample and formalization**:
  - Counterexample: [`erratum2_stationary_root_nonunique_counterexample`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean) at $\lambda = 1$, $q = 1/2$, $a = 33/16$, showing that $x_{\mathrm{lower}} = 1/16 > 0$ satisfies $x - a + \lambda q \operatorname{sgn}(x) x^{q-1} = 0$ yet has strictly larger objective value than $0$ and does not belong to `Optimization.nonconvexLqProxSet 1 (1 / 2) (33 / 16)`, whereas $x_{\mathrm{upper}} = \mathrm{Optimization.nonconvexLqStationaryRoot}\;1\;(1/2)\;(33/16) > x_{\mathrm{lower}}$ is the unique global minimizer.
  - Amended formulation: `Optimization.existsUnique_nonconvexLqRoot`, `Optimization.nonconvexLqStationaryRoot`, and [`lemma1_prox_iff`](Papers/arxiv_2503_23981/PAMAlgorithm.lean).

---

### 3. Omitted Proximal Term in the $W_t$-Subproblem Gradient (`FedSSP.tex` lines 186 and 203–209, Eq. (8) vs. Eq. (11))

- **Compiled Source Statement**: In Subsection 2.1, the $W_t$-subproblem objective $g(W_t)$ in Eq. (8) includes the proximal term $+\frac{\tau_1}{2}\|W_t - W_t^k\|_{\mathrm{F}}^2$ (line 186), whereas the Euclidean gradient formula in Eq. (11) (lines 203–209) writes
  $$\nabla_{W_t} g(W_t) = -2 S_t W_t + \beta_1 (W_t - U_t) + \beta_2 (W_t - V_t) + \beta_3 (W_t - Z),$$
  omitting $+\tau_1 (W_t - W_t^k)$.
- **Note**: Unlike normal terms proportional to $W_t$, the omitted vector $\tau_1 (W_t - W_t^k)$ does not lie in the kernel of the Stiefel/Grassmann tangent space projection $\mathcal{P}_{W_t}(A) = A - W_t \operatorname{sym}(W_t^\top A)$ in Eq. (12). Therefore, omitting $+\tau_1 (W_t - W_t^k)$ produces both an incorrect Euclidean gradient and an incorrect Riemannian gradient whenever $\tau_1 \ne 0$ and $\mathcal{P}_{W_t}(W_t - W_t^k) \ne 0$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum3_wSubproblem_grad_counterexample`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean) on $\mathrm{St}(3, 2)$ with $\tau_1 = 1$, proving that the formula without $\tau_1 (W - W_k)$ fails to define the Fréchet derivative of [`wSubproblemRestrictedObj`](Papers/arxiv_2503_23981/WSubproblem.lean) and has a strictly different tangent projection under `WeightedStiefel.weightedStiefelProj 1 W`.
  - Amended formulation: [`wSubproblemEucGrad`](Papers/arxiv_2503_23981/WSubproblem.lean), [`wSubproblemRiemGrad`](Papers/arxiv_2503_23981/WSubproblem.lean), [`hasFDerivAt_wSubproblemRestrictedObj`](Papers/arxiv_2503_23981/WSubproblem.lean), and [`hasDerivAt_wSubproblemObj_stiefelExpCurve`](Papers/arxiv_2503_23981/WSubproblem.lean).

---

### 4. Regularization Parameter Scaling in Consensus Reformulation (`FedSSP.tex` lines 89–94 vs. lines 111–118, Eq. (3) vs. Eq. (4))

- **Compiled Source Statement**: Section 1 (Eq. (3), lines 89–94) formulates FedSSP as
  $$\min_W \sum_{t=1}^N \|(I - W W^\top) X_t\|_{\mathrm{F}}^2 + \lambda_1 \|W\|_{2,p}^p + \lambda_2 \|W\|_q^q \quad \text{s.t. } W^\top W = I,$$
  and Section 2 (Eq. (4), lines 111–118) rewrites it with local copies $W_t$ and consensus variable $Z$ as
  $$\min_{W_t, Z} \sum_{t=1}^N \left\{ \|(I - W_t W_t^\top) X_t\|_{\mathrm{F}}^2 + \lambda_1 \|W_t\|_{2,p}^p + \lambda_2 \|W_t\|_q^q \right\} \quad \text{s.t. } W_t^\top W_t = I,\; W_t = Z.$$
- **Note**: Under the consensus constraint $W_t = Z$ for all $t \in \{1, \dots, N\}$, summing $\lambda_1 \|W_t\|_{2,p}^p + \lambda_2 \|W_t\|_q^q$ over $t = 1, \dots, N$ multiplies both regularization parameters by $N$ relative to Eq. (3). For $N \ge 2$, this changes both objective values and global minimizers on the Stiefel manifold unless $(\lambda_1, \lambda_2)$ inside the sum are rescaled to $(\lambda_1 / N, \lambda_2 / N)$ (or the sparsity terms are placed outside the sum over $t$).
- **Counterexample and formalization**:
  - Counterexample: [`erratum4_consensus_scaling_counterexample`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean) for $N = 2$ on $\mathrm{St}(3, 2)$, constructing explicit gateway matrices $X_0, X_1$ and Stiefel frames $Z_0, Z_1 \in \mathrm{St}(3, 2)$ such that $Z_0$ globally minimizes the unscaled consensus objective in Eq. (4) over $\mathrm{St}(3, 2)$ while $Z_1$ achieves a strictly smaller objective value than $Z_0$ in Eq. (3) (and in the normalized consensus objective).
  - Amended formulation: [`fedSSPConsensusObj_eq_scaled`](Papers/arxiv_2503_23981/Model.lean) and [`fedSSPConsensusObj_div_eq`](Papers/arxiv_2503_23981/Model.lean).

---

### 5. Inequality Direction in Armijo Backtracking Line Search (`FedSSP.tex` lines 234–235, Algorithm 2 Step 5)

- **Compiled Source Statement**: In Algorithm 2 (Step 5, lines 234–235), the backtracking line search condition for step size $t^k$ along descent direction $\xi^k$ with $0 < c < 1$ is written as
  $$f(\mathcal{R}_{W^k}(t^k \xi^k)) \geq f(W^k) + c t^k \operatorname{Tr}(\eta^{k\top} \xi^k).$$
- **Note**: For a Riemannian descent direction $\langle \eta^k, \xi^k \rangle_{\mathrm{F}} = \operatorname{Tr}(\eta^{k\top} \xi^k) < 0$ and $c \in (0, 1)$, first-order Taylor expansion along the retraction curve satisfies $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} f(\mathcal{R}_{W^k}(t \xi^k)) = \langle \eta^k, \xi^k \rangle_{\mathrm{F}} < c \langle \eta^k, \xi^k \rangle_{\mathrm{F}} < 0$. Hence every sufficiently small step size $t \in (0, \delta)$ satisfies the strict reverse inequality
  $$f(\mathcal{R}_{W^k}(t \xi^k)) < f(W^k) + c t \operatorname{Tr}(\eta^{k\top} \xi^k) < f(W^k),$$
  so the printed $\ge$ test rejects valid small sufficient-decrease steps and accepts non-decreasing steps such as $t^k = 0$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum5_armijo_sign_counterexample`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean) on $\mathrm{St}(3, 2)$ along the steepest-descent direction $\xi = -\operatorname{grad} g(W)$ with $c = 1/2$, proving that every $t \in (0, \delta)$ satisfies the strict `<` Armijo decrease condition while failing the printed `≥` inequality.
  - Amended formulation: [`exists_armijo_step_stiefelExpCurve`](Papers/arxiv_2503_23981/WSubproblem.lean).

## Source & Attribution

- **Title**: *Federated Structured Sparse PCA for Anomaly Detection in IoT Networks*
- **Author(s)**: Chenyi Huang, Xianchao Xiu
- **Copyright**: Copyright © 2025 Chenyi Huang, Xianchao Xiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23981 (`arXiv:2503.23981v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Version**: `arXiv:2503.23981v3` (`FedSSP.tex`).
- **Mathematical Scope**:
  - Formalizes all mathematical models, reformulations, subproblem optimality results, closed-form proximal characterizations, PAM descent and step-norm convergence guarantees, PCA reconstruction anomaly scores, and binary intrusion detection metrics across Sections 1–3 of `FedSSP.tex` (`arXiv:2503.23981v3`).
  - Five mathematical discrepancies in the compiled preprint (`arXiv:2503.23981v3`) are documented in `## Formalization Notes` with compiling Lean counterexamples and amended statements in [`ErrataAndWitnesses.lean`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean).
  - Empirical TON-IoT intrusion detection dataset experiments (Tables I–II and Figs. 1–2 in Section 3) are empirical benchmarks rather than deductive theorems and are not executed as dataset proofs; the mathematical formulas for the reconstruction anomaly score and all five binary evaluation metrics are formalized and verified.

## Module Overview & Source Correspondence

| Module | Source Section (`FedSSP.tex`, `arXiv:2503.23981v3`) | Main Formalized Results |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2503_23981/Model.lean) | Section 1, Section 2 intro, Section 3 | `distributedPCAObj`, `fedPGObj`, `fedSSPObj`, `fedSSPConsensusObj`, `fedSSPSplittingObj`, `stiefelIndicator`, `fedSSPLocalPenaltyObj`, `fedSSPPenaltyObj`, `fedSSPPenaltyExtendedObj`, `wSubproblemObj`, formulation equivalences (`fedPGObj_eq_distributedPCAObj_of_consensus`, `fedSSPObj_zero_reg_eq_distributedPCAObj`, `fedSSPConsensusObj_eq_scaled`, `fedSSPConsensusObj_div_eq`, `fedSSPSplittingObj_eq_consensus`, `fedSSPPenaltyObj_eq_splitting_of_feasible`, `fedSSPSplittingObj_le_fedSSPPenaltyObj`, `fedSSPPenaltyExtendedObj_eq_coe_of_stiefel`, `fedSSPPenaltyExtendedObj_eq_top_of_not_stiefel`), `anomalyReconScore` (Pythagorean identity and $O(m)$ invariance), and `binaryAccuracy`, `binaryPrecision`, `binaryRecall`, `binaryFNR`, `binaryF1` |
| [`WSubproblem.lean`](Papers/arxiv_2503_23981/WSubproblem.lean) | Subsection 2.1, Algorithm 2 | `wSubproblemRestrictedObj`, `wSubproblemObj_eq_restricted_of_stiefel`, `wSubproblemEucGrad`, `wSubproblemUnconstrainedEucGrad`, `wSubproblemRiemGrad`, `wSubproblemRiemGrad_eq_sub_symPart`, `isInWeightedStiefelTangent_wSubproblemRiemGrad`, `weightedStiefelProj_unconstrainedEucGrad_eq_wSubproblemRiemGrad`, `hasFDerivAt_wSubproblemRestrictedObj`, `hasFDerivAt_wSubproblemObj`, `hasDerivAt_wSubproblemObj_stiefelExpCurve`, `stiefelExpCurve_mem_stiefelMatrixSet`, `grassmannCGWeight`, `grassmannVectorTransport`, `grassmannCGSearchDir`, `isInWeightedStiefelTangent_grassmannCGSearchDir`, `exists_armijo_step_stiefelExpCurve` |
| [`PAMAlgorithm.lean`](Papers/arxiv_2503_23981/PAMAlgorithm.lean) | Subsections 2.2–2.4, Lemma 2.1, Algorithm 1 | `uSubproblemObj`, `uSubproblemCenter`, `scalarLqProxSelect`, `uSubproblemUpdate`, `lemma1_prox_iff`, `isMinOn_uSubproblem_of_mem`, `isMinOn_uSubproblemUpdate`, `vSubproblemObj`, `vSubproblemCenter`, `vSubproblemUpdate`, `isMinOn_vSubproblem_of_mem`, `isMinOn_vSubproblemUpdate`, `zSubproblemObj`, `zSubproblemUpdate`, `zSubproblemObj_eq_min_add_sq`, `isMinOn_zSubproblemUpdate`, `existsUnique_isMinOn_zSubproblem`, `IsPAMStep`, `exists_isPAMStep`, `exists_pamSequence`, `pamStep_sufficient_decrease`, `pamSequence_antitone_and_summable` |
| [`ErrataAndWitnesses.lean`](Papers/arxiv_2503_23981/ErrataAndWitnesses.lean) | Sections 1–3 discrepancies & non-vacuity | `erratum1_threshold_exponent_counterexample`, `erratum2_stationary_root_nonunique_counterexample`, `erratum3_wSubproblem_grad_counterexample`, `erratum4_consensus_scaling_counterexample`, `erratum5_armijo_sign_counterexample`, `exists_fedSSP_intended_domain_joint_witness` |
| [`../arxiv-2503.23981.lean`](Papers/arxiv_2503_23981/) | Full paper umbrella | Re-exports all four paper modules under `Papers.arxiv_2503_23981` |
