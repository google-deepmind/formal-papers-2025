# Formalization of `arXiv:2501.12678v1`: Manifold Learning and Optimization Using Tangent Space Proxies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, claims, lemmas, and algorithmic invariants in Ryan A. Robinett, Lorenzo Orecchia, and Samantha J. Riesenfeld, *"Manifold learning and optimization using tangent space proxies"* (`arXiv:2501.12678v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the mathematical statement discrepancies, missing hypotheses, and formula corrections identified in the active compiled source (`ex_article.tex` and `ex_supplement.tex`, `arXiv:2501.12678v1`), together with the Lean 4 counterexample witnesses and amended theorems formalized in `Papers.arxiv_2501_12678`. All counterexamples are verified on genuine domain objects satisfying the paper's stated assumptions.

---

### 1. Geodesic Second-Order Integral Formula Sign (`eqn:quasi_difference_full`)

- **Source location**: Appendix A.2, `ex_supplement.tex` lines 53–66 (`eqn:quasi_difference_full`, `arXiv:2501.12678v1`).
- **Note**: From the geodesic ODE $\ddot{\xi}^\lambda + \Gamma^\lambda_{\mu\nu}\dot{\xi}^\mu\dot{\xi}^\nu = 0$ with $\vec{\xi}(0) = \varphi(p)$ and $\dot{\vec{\xi}}(0) = \vec{\tau}$, integration by parts gives
  $$\xi^\lambda(1) = \varphi(p)^\lambda + \tau^\lambda - \int_0^1 (1 - t)\Gamma^\lambda_{\mu\nu}\dot{\xi}^\mu\dot{\xi}^\nu\,dt.$$
  Equation (A.1) prints a `+` sign before the integral.
- **Lean counterexample**: `Papers.arxiv_2501_12678.chartGeodesic_printed_plus_sign_ne` (`AtlasGraph/Retraction.lean`) constructs the explicit 1D geodesic $\xi(t) = \frac{1}{2}\ln(1 + 2t)$ solving $\ddot{\xi} + 2\dot{\xi}^2 = 0$ on $[0, 1]$ (`isChartGeodesic_logGeodesicCurve`) and proves $\xi(1) \ne \xi(0) + \dot{\xi}(0) + \int_0^1 (1 - t)\Gamma \dot{\xi}(t)^2\,dt$.
- **Lean amended theorem**: `Papers.arxiv_2501_12678.chartGeodesic_endpoint_eq` (`AtlasGraph/Retraction.lean`).

### 2. Parallel Transport Approximation Error Order When $\Gamma(\vec{\xi}_0) \ne 0$

- **Source location**: §3.4.1 (`ex_article.tex` line 284) and Appendix B (`app:vec_trans`, `ex_supplement.tex` lines 85–97, `arXiv:2501.12678v1`).
- **Note**: Appendix B bounds the variation term $\tau^m \int_0^1 (\sigma^l - \sigma_0^l)\Gamma^k_{ml}\,dt$ at $O(\|\vec{\sigma}_0\|_{\overline{\mathfrak{g}}}\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$ while noting that the basepoint term $\tau^m \sigma_0^l \int_0^1 \Gamma^k_{ml}\,dt$ is of order $O(\|\vec{\sigma}_0\|_{\overline{\mathfrak{g}}}\|\vec{\tau}\|_{\overline{\mathfrak{g}}})$. Thus the overall transport error $\mathcal{T}_{p\to q}\vec{w} - \mathcal{P}^{\mathbf{Ret}_p}_{p\to q}\vec{w}$ is $O(\|\vec{\sigma}_0\|_{\overline{\mathfrak{g}}}\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$ when the basepoint Christoffel symbols vanish ($\Gamma(\vec{\xi}(0)) = 0$), whereas generically it has linear order $\Theta(\|\vec{\sigma}_0\|_{\overline{\mathfrak{g}}}\|\vec{\tau}\|_{\overline{\mathfrak{g}}})$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.transportError_first_order_of_const_christoffel` (`AtlasGraph/VectorTransport.lean`) solves the 1D parallel transport ODE with $\Gamma = 1$ explicitly ($\sigma(t) = e^{-t\tau_0}\sigma_0$), showing $\sigma_0 - \sigma(1) = (1 - e^{-\tau_0})\sigma_0$ with $\left.\frac{d}{du}\right|_{u=0}(1 - e^{-u})\sigma_0 = \sigma_0$.
- **Lean amended theorems**: `Papers.arxiv_2501_12678.chartVectorTransport_sub_parallelTransport_decomp`, `abs_transportError_le_of_vanishing_basepoint`, and `pullbackMetric_transportError_le_of_vanishing_basepoint` (`AtlasGraph/VectorTransport.lean`).

### 3. Spatially Varying Christoffel Symbols in Lemma B.1 (`lem:sig_tau_induction`)

- **Source location**: Appendix B, `ex_supplement.tex` lines 99–104 (`lem:sig_tau_induction`, `arXiv:2501.12678v1`).
- **Note**: Lemma B.1 states that $\vec{\sigma}_0^{(d)}$ is homogeneously of order $d$ in both $\vec{\tau}$ and the Christoffel symbols $\Gamma$. For constant Christoffel symbols $\Gamma_0$, homogeneity of degree $d$ in both $\vec{\tau}$ and $\Gamma_0$ holds; for spatially varying Christoffel symbols ($\partial \Gamma \ne 0$) and $d \ge 2$, rescaling $\Gamma \mapsto c\Gamma$ introduces lower-degree terms from $\partial\Gamma$ derivatives.
- **Lean counterexample**: `Papers.arxiv_2501_12678.transportSecondDeriv_varying_christoffel` and `lemma_b1_nonconstant_christoffel_counterexample` (`AtlasGraph/VectorTransport.lean`) show that for $\Gamma_c(\xi) = c\xi$ along $\xi(t) = t\tau_0$, the exact parallel transport curve $\sigma_c(t) = s_0 e^{-\frac{1}{2} c \tau_0^2 t^2}$ has $\ddot{\sigma}_c(0) = -c\tau_0^2 s_0$, so rescaling $\Gamma_0 \mapsto 2\Gamma_0$ gives $\ddot{\sigma}_2(0) = -2 \ne -4 = 2^2 \ddot{\sigma}_1(0)$.
- **Lean amended theorems**: `Papers.arxiv_2501_12678.iteratedDeriv_eq_sigmaTimeDerivAtZero`, `iteratedDeriv_parallelTransport_linear_comb`, `iteratedDeriv_parallelTransport_smul_tau`, `iteratedDeriv_parallelTransport_smul_christoffel`, `sigmaTimeDerivAtZero_linear_comb`, `sigmaTimeDerivAtZero_smul_tau`, and `sigmaTimeDerivAtZero_smul_christoffel` (`AtlasGraph/VectorTransport.lean`).

### 4. Entrywise Bound in Claim 3 (`clm:when_transition`)

- **Source location**: §4.1.1 (`ex_article.tex` lines 329–331) and Appendix C.1 (`clm:when_transition`, `ex_supplement.tex` lines 128–133, `arXiv:2501.12678v1`).
- **Note**: Claim 3 asserts that an Ehresmann chart point $A \in \mathbb{R}^{(n-k)\times k}$ is closer to the center of its home chart than to the center of any other Ehresmann chart if all entries satisfy $|A_{ij}| < 1$. That condition is necessary and sufficient for single-axis perturbations ($k$ arbitrary) and for rank $k = 1$ ($\mathbb{R}\mathrm{P}^m$) against adjacent charts, but fails when $k \ge 2$ and $n - k \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.counterexampleMatrixC1_closer_to_opposite_center` (`Grassmannian/DistanceFrechet.lean`) exhibits $A = \frac{4}{5}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} \in \mathbb{R}^{2\times 2}$ ($|A_{ij}| = 4/5 < 1$), whose lifted projector $\varphi_0^{-1}(A)$ has Frobenius inner product $50/57$ with `ehresmannCenter₀ 2 2` vs. $64/57$ with the opposite Ehresmann center.
- **Lean amended theorems**: `Papers.arxiv_2501_12678.coordPerturb_closer_to_center₀_iff`, `closer_to_center₀_of_rank_one_entry_abs_lt_one`, `closer_to_center₀_of_lower_diag_lt_upper_diag`, and the Frobenius condition $\sum_{i,j} A_{ij}^2 < 1$ in `closer_to_center₀_of_sum_sq_lt_one` (`Grassmannian/DistanceFrechet.lean`).

### 5. Stale Permutation Matrix in Algorithm 5 (`alg:grass_trans_map`)

- **Source location**: Appendix C, Algorithm 5 (`alg:grass_trans_map`, `ex_supplement.tex` lines 107–124, `arXiv:2501.12678v1`).
- **Note**: Line 112 sets $P \gets \mathrm{permutation\_matrix}(i_1,\ldots,i_k)$, line 114 overwrites $i_1,\ldots,i_k \gets \mathrm{ATLAS\_identify\_chart}(Y)$, and line 117 updates $Q_A \gets P \tilde{Q}_A P^\top$ without recomputing $P$ from the new indices $i_1,\ldots,i_k$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.alg5TransitionFrame_stale_perm_ne` (`Grassmannian/AdHocCharts.lean`) shows at $k = m = 1, Q = I_2, \pi_1 = 1, \pi_2 = \mathrm{swap}, A = (1)$ that using the stale permutation $P_{\pi_1}$ gives `(inl 0, inr 0)` entry $-1/2 \ne 1/2$, failing to map `ehresmannCenter π₂` to `ehresmannChartInv π₁ A`.
- **Lean repaired declarations**: `Papers.arxiv_2501_12678.alg5TransitionFrame` and `alg5TransitionFrame_spec` (`Grassmannian/AdHocCharts.lean`).

### 6. Neumann/Binomial Series Proofs in Appendix F.2 (Lemmas F.1 & F.4)

- **Source location**: Appendix F.2, `ex_supplement.tex` lines 745–751 (`lem:Q_A_lem_2`) and lines 784–792 (`len:A_commutes_with_root`, `arXiv:2501.12678v1`).
- **Note**: The proof bodies expand $(I + A^\top A)^{-1}$ and $\sqrt{I + A^\top A}$ via Neumann/binomial power series in $A^\top A$ and $AA^\top$, which diverge whenever $\|A\|_2 \ge 1$. (In line 793, the symmetry note also writes $I_n$ in place of $I_{n-k}$.) The matrix identities themselves remain valid unconditionally for all $A \in \mathbb{R}^{m \times k}$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.neumann_series_not_summable_of_entry_two` (`Grassmannian/AdHocCharts.lean`) shows at $A = (2) \in \mathbb{R}^{1\times 1}$ that neither $\sum_j (-1)^j (A^\top A)^j$ nor $\sum_j \left|\binom{1/2}{j}\right| (-A^\top A)^j$ is summable.
- **Lean amended theorems**: `Papers.arxiv_2501_12678.inv_one_add_transpose_mul_self_mul_transpose`, `inv_one_add_transpose_mul_self_add`, `mul_inv_one_add_transpose_mul_self_add`, `mul_sqrt_one_add_transpose_mul_self`, and `mul_sqrt_inv_one_add_transpose_mul_self` (`Grassmannian/AdHocCharts.lean`), proved unconditionally via algebraic resolvent multiplication and continuous functional calculus.

### 7. Grassmann Manifold Diameter Formula in Appendix C.3 Footnote 7

- **Source location**: Appendix C.3, `ex_supplement.tex` line 300, footnote 7 (`sec:geodesic_power_distribution`, `arXiv:2501.12678v1`).
- **Note**: Footnote 7 prints $\delta_{\max} = \frac{\pi}{2}\sqrt{\max\{k, n - k\}}$. Since at most $\min(k, n - k)$ principal angles between two $k$-dimensional subspaces of $\mathbb{R}^n$ can be nonzero, the true maximum geodesic distance on $\mathbf{Gr}_{n,k}$ is $\frac{\pi}{2}\sqrt{\min(k, n - k)}$.
- **Lean counterexample & theorem**: `Papers.arxiv_2501_12678.gr31_diameter_strictly_lt_grassmannMaxDist` (`Grassmannian/DistanceFrechet.lean`) proves that for all nonzero spanning vectors $U_P, U_Q \in \mathbb{R}^{3\times 1}$ on $\mathbf{Gr}_{3,1}$, the Grassmann distance is at most `grassmannTrueMaxDist 3 1 = π / 2` (attained at orthogonal vectors $e_0, e_1$), which is strictly smaller than `grassmannMaxDist 3 1 = (π / 2) * √2`.
- **Lean amended definition**: `Papers.arxiv_2501_12678.grassmannTrueMaxDist` and `rankOne_grassmannDist_eq_arccos` (`Grassmannian/DistanceFrechet.lean`).

### 8. Off-Diagonal Feature Scaling in the SVM Quadratic Kernel Trick

- **Source location**: Appendix G.3, `ex_supplement.tex` line 882 (`sec:kernel_trick`, `arXiv:2501.12678v1`).
- **Note**: The feature map $\varphi'(\vec{x}) = (\vec{x} \mid x_1^2 \mid 2 x_1 x_2 \mid \dots \mid x_d^2)^\top$ scales mixed monomials $x_i x_j$ ($i < j$) by $2$, giving coefficient $4$ instead of $2$ in the dot product $\varphi'(\vec{x}) \cdot \varphi'(\vec{y})$. Scaling mixed terms by $\sqrt{2}$ yields the exact inner product $\vec{x}^\top\vec{y} + (\vec{x}^\top\vec{y})^2$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.paperFeatureMap_dotProduct_ne_quadKernel` (`PointCloud/KernelBoundary.lean`) shows at $d = 2$, $\vec{x} = \vec{y} = (1, 1)^\top$ that `paperFeatureMap2 ![1, 1] ⬝ᵥ paperFeatureMap2 ![1, 1] = 8 ≠ 6 = quadKernel ![1, 1] ![1, 1]`.
- **Lean repaired declarations**: `Papers.arxiv_2501_12678.upperTriQuadFeature` and `upperTriQuadFeature_dotProduct` (`PointCloud/KernelBoundary.lean`).

### 9. Claim 7(a): Completed-Square Discriminant and Radical Endpoints (`clm:naive_approx_dist`)

- **Source location**: Appendix G.4, `ex_supplement.tex` lines 916–918 and 940–944 (`clm:naive_approx_dist` (a), `arXiv:2501.12678v1`).
- **Note**: Completing the square gives $t^2 + 2a_i t + b_i = (t + a_i)^2 + (b_i - a_i^2)$ rather than $(t + a_i)^2 + (b_i - a_i)$. Consequently, Case (a) requires $b_i - a_i^2$ in place of $b_i - a_i$ throughout, and the radical evaluations at $t = 1$ and $t = 0$ are $\sqrt{1 + 2a_i + b_i}$ and $\sqrt{b_i}$ rather than $\sqrt{1 + a_i + a_i^2 + b_i}$ and $\sqrt{a_i^2 - a_i + b_i}$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.claim_g3a_paper_discriminant_neg_counterexample` (`PointCloud/NaiveDist.lean`) exhibits $d = m = 1, K_0 = (1), \vec{\xi}_0 = (1), \vec{\xi}_1 = (4)$, where the quadratic coefficient is $81 > 0$, $a_i = 1/3$, $b_i = 2/9$, the printed $b_i - a_i = -1/9 < 0$ falls outside the square-root domain, and the true discriminant is $b_i - a_i^2 = 1/9 > 0$.
- **Lean amended theorems**: `Papers.arxiv_2501_12678.naiveA_sq_lt_naiveB` and `naiveApproxDist_eq_closed_form_pos` (`PointCloud/NaiveDist.lean`).

### 10. Claim 7(b): Degenerate Zero Denominator (`clm:naive_approx_dist`)

- **Source location**: Appendix G.4, `ex_supplement.tex` lines 920–924 and 946–951 (`clm:naive_approx_dist` (b), `arXiv:2501.12678v1`).
- **Note**: Since $\mu_{i00} + \mu_{i11} - 2\mu_{i01} = \sum_j (\kappa_{ij1} - \kappa_{ij0})^2$, the Case (b) hypothesis $\mu_{i00} + \mu_{i11} - 2\mu_{i01} = 0$ forces $\kappa_{ij1} = \kappa_{ij0}$ for all $j$, hence $\mu_{i01} - \mu_{i00} = 0$ identically. Thus the Case (b) formula $\frac{1}{3(\mu_{i01} - \mu_{i00})}(\dots)$ always divides by zero, whereas the integrand is constant and $\tilde{d}_i(\vec{\xi}_0, \vec{\xi}_1) = \sqrt{\lambda + \mu_{i00}}$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.claim_g3b_paper_div_by_zero_counterexample` (`PointCloud/NaiveDist.lean`) shows for $d = m = 1, K = 0, \vec{\xi}_0 = (0), \vec{\xi}_1 = (1)$ that the Case (b) hypothesis holds, $3(\mu_{i01} - \mu_{i00}) = 0$, and $\tilde{d}_i(\vec{\xi}_0, \vec{\xi}_1) = 1$.
- **Lean amended theorems**: `Papers.arxiv_2501_12678.naiveMu01_eq_naiveMu00_of_quadCoeff_eq_zero` and `naiveApproxDist_eq_sqrt_of_quadCoeff_eq_zero` (`PointCloud/NaiveDist.lean`).

### 11. Approximate Riemannian Logarithm Update Indices and Cross-Chart Transport (`alg:riem_log`)

- **Source location**: §5.2.5, Algorithm 7 (`alg:riem_log`, `ex_article.tex` lines 664, 684, 686, 690, and 693, `arXiv:2501.12678v1`).
- **Note**:
  1. Line 664 computes $\vec{x}^* \gets \frac{1}{2} M_{i^*} K_{i^*} (\vec{\xi}\otimes\vec{\xi}) + L_{i^*}\vec{\xi} + \vec{c}_{i^*}$ using the basepoint $\vec{\xi}$ instead of $\vec{\xi}^*$.
  2. Line 684 maps $\vec{\xi}_{\mathrm{dq}}$ to chart $\tilde{i}$ via $L_{\tilde{i}}^\top(\frac{1}{2}M_{i_{\mathrm{dq}}}K_{i_{\mathrm{dq}}}(\vec{\xi}_{\mathrm{dq}}\otimes\vec{\xi}_{\mathrm{dq}}) + L_{i_{\mathrm{dq}}}\vec{\xi}_{\mathrm{dq}} + \vec{c}_{i_{\mathrm{dq}}})$, omitting $-\vec{c}_{\tilde{i}}$ inside the parentheses.
  3. Line 686 transforms the cumulative tangent vector $\vec{\xi}'$ by an affine chart map in an unspecified index $i'$ rather than by the differential vector transport $L_{\tilde{i}}^\top [D\tilde{\varphi}_{i_{\mathrm{dq}}}^{-1}]_{\vec{\xi}_{\mathrm{dq}}}(\vec{\xi}')$, failing to map $0$ to $0$ when $\vec{c}_{i_{\mathrm{dq}}} \ne 0$.
  4. Line 690 (`else` branch) updates $i_{\mathrm{dq}} \gets \tilde{i}$ while omitting $\vec{\xi}_{\mathrm{dq}} \gets \tilde{\xi}$ (present in the `if` branch line 681), leaving $\vec{\xi}_{\mathrm{dq}}$ stale on the following step.
  5. Line 693 computes $\vec{\xi}' \gets \vec{\xi}' - \vec{\xi}$ rather than $\vec{\xi}' + (\vec{\xi}_{\mathrm{dq}} - \vec{\xi})$, omitting $+\,\vec{\xi}_{\mathrm{dq}}$ and dropping the final displacement from the last dequeued vertex to the basepoint $\vec{\xi}$.
- **Lean counterexamples**: `Papers.arxiv_2501_12678.alg7_line664_lookup_ne`, `alg7_line684_omitted_center_ne`, `alg7_line686_affine_accum_ne`, `alg7_line690_missing_dq_update_ne`, and `alg7_line693_omitted_dq_ne` (`PointCloud/NaiveDist.lean`).
- **Lean repaired declarations**: `Papers.arxiv_2501_12678.approxRiemLogStep`, `approxRiemLogPath`, `approxRiemLogPath_sameChart_eq_quasiEuclideanLog`, and `approxRiemLogPath_flat_shifted_eq` (`PointCloud/NaiveDist.lean`).

### 12. Permutation Conjugation Order in General Ad Hoc Chart Centering (`eqn:qa_action_general`)

- **Source location**: §4.1.2, Equation (4.3) (`eqn:qa_action_general`, `ex_article.tex` lines 360–366, `arXiv:2501.12678v1`).
- **Note**: Equation (4.3) writes $\varphi_{i_1,\ldots,i_k}^{-1}(A) = Q_A P_{i_1,\ldots,i_k} \mathrm{diag}(I_k, 0_{n-k}) P_{i_1,\ldots,i_k}^\top Q_A^\top$, applying $Q_A$ outside the Ehresmann chart permutation $P_\pi$ instead of conjugating $Q_A$ by $P_\pi$ (as done in Algorithm 5 via $P_\pi \tilde{Q}_A P_\pi^\top$). Whenever $\pi \neq 1$ and $A \neq 0$, external multiplication by $Q_A$ acts in the standard coordinates rather than the $\pi$-permuted chart coordinates. Conjugating by $P_\pi$ yields $(P_\pi Q_A P_\pi^\top)\,\mathrm{ehresmannCenter}\,\pi\,(P_\pi Q_A P_\pi^\top)^\top = \varphi_\pi^{-1}(A)$.
- **Lean counterexample**: `Papers.arxiv_2501_12678.qa_action_general_printed_ne` (`Grassmannian/AdHocCharts.lean`) shows at $k = m = 1, A = (1), \pi = \mathrm{swap}$ that $(Q_A\,\mathrm{ehresmannCenter}\,\pi\,Q_A^\top)_{(\mathrm{inl}\,0, \mathrm{inr}\,0)} = -1/2 \neq 1/2 = \varphi_\pi^{-1}(A)_{(\mathrm{inl}\,0, \mathrm{inr}\,0)}$.
- **Lean repaired theorem**: `Papers.arxiv_2501_12678.orthMatrixQA_action_center` (`Grassmannian/AdHocCharts.lean`).

## Source & Attribution

- **Title**: *Manifold learning and optimization using tangent space proxies*
- **Author(s)**: Ryan A. Robinett, Lorenzo Orecchia, Samantha J. Riesenfeld
- **Copyright**: Copyright © 2025 Ryan A. Robinett, Lorenzo Orecchia, Samantha J. Riesenfeld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12678 (`arXiv:2501.12678v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Axiom footprint**: Every theorem in `Papers.arxiv_2501_12678` compiles strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source version**: Formalized against `arXiv:2501.12678v1` (`ex_article.tex` and `ex_supplement.tex`), covering only the active compiled LaTeX text prior to `\end{document}`.
- **Outside formal proof scope**:
  - Manifold reconstruction of a diffeomorphic quotient $\overline{\mathcal{M}} = (\bigsqcup_\alpha \mathcal{V}_\alpha)/\!\sim$ from an abstract atlas graph (§3.2, citing Lee Lemma 1.35).
  - Empirical timing/convergence experiments on synthetic geodesic power distributions (`§4.2`, Fig. 1), Ripser persistent-homology and nearest-neighbor distance benchmarks (`§5.3.2–§5.3.3`, Figs. 5–6, App. D.1 and D.3), and the 2,000-step forward-Euler RPB run (`§6`, Fig. 7, App. E.1 parameter heuristics).
- **Verified statement repairs**: Where literal formulas in `arXiv:2501.12678v1` fail as stated, `Papers.arxiv_2501_12678` proves explicit Lean counterexamples on genuine intended-domain carriers together with the sharp amended theorems; see `## Formalization Notes`.

## Module Inventory

| Module | Paper Section(s) & Labels | Key Declarations |
|:--- |:--- |:--- |
| [`AtlasGraph/Charts.lean`](Papers/arxiv_2501_12678/AtlasGraph/Charts.lean) | §3.1–§3.3 (`sec:top_mfld`, `sec:atlas_graph_spec`, `sec:atlas_graph_met`, `eqn:transition_map`, `eqn:g_bar`) | `transitionDomain`, `transitionMap`, `IsContDiffAtlas`, `atlasSimpleGraph`, `AtlasGraph`, `isContDiffAtlas_chartAt`, `pullbackMetric`, `chartPullbackMetric_eq_contMDiffPullback`, `pullbackMetric_equiv_norm_sq` |
| [`AtlasGraph/Retraction.lean`](Papers/arxiv_2501_12678/AtlasGraph/Retraction.lean) | §3.4 & App. A (`sec:descent`, `clm:quasi_euclidean_approx`, `app:quasi_euclidean`, `app:quasi_instability`, `eqn:quasi_difference_full`) | `quasiEuclideanChartUpdate`, `quasiEuclideanLog`, `IsChartRetraction`, `IsChartRetractionFamily`, `manifoldChartExpMap`, `exists_pullbackMetric_manifoldChartExpMap_sub_quasiEuclideanChartUpdate_le`, `chartGeodesic_endpoint_eq`, `isChartGeodesic_zero_eq_affine`, `chartGeodesic_printed_plus_sign_ne` |
| [`AtlasGraph/VectorTransport.lean`](Papers/arxiv_2501_12678/AtlasGraph/VectorTransport.lean) | §3.4.1 & App. B (`sec:vector_transport_def`, `app:vec_trans`, `eqn:component_of_par`, `lem:sig_tau_induction`) | `identityVectorTransport`, `chartVectorTransport`, `IsChartParallelTransport`, `eq_initial_of_isChartParallelTransport_zero`, `chartVectorTransport_sub_parallelTransport_decomp`, `parallelTransport_sub_initial_le`, `abs_transportError_le_of_vanishing_basepoint`, `pullbackMetric_transportError_le_of_vanishing_basepoint`, `iteratedDeriv_eq_sigmaTimeDerivAtZero`, `lemma_b1_nonconstant_christoffel_counterexample` |
| [`Grassmannian/Projection.lean`](Papers/arxiv_2501_12678/Grassmannian/Projection.lean) | §4.1.1 & App. F.1 (`sec:ehresmann`, `eqn:permutation_indices`, `sec:ingestion`, `eqn:ingestion_general`, Algs. 3–4) | `Matrix.IsOrthProjMatrix`, `IsGrassmannProj`, `Matrix.colProjMatrix`, `isGrassmannProj_colProjMatrix`, `Equiv.Perm.permMatrix`, `orderedEhresmannPerm`, `ehresmannCenter`, `ehresmannCenter_orderedEhresmannPerm_injective`, `ehresmannChartInv`, `ehresmannChartInv_injective`, `exists_orderedEhresmannChartInv_eq_of_isGrassmannProj`, `trace_mul_ehresmannCenter_le_topK`, `ingestMatrix`, `starProjectionMap_permGraph_transpose` |
| [`Grassmannian/AdHocCharts.lean`](Papers/arxiv_2501_12678/Grassmannian/AdHocCharts.lean) | §4.1.2, Alg. 2, Alg. 5 & App. F.2 (`sec:ad_hoc`, `clm:Q_A`, `eqn:qa_action_general`, `lem:Q_A_lem_1`–`3`, `len:A_commutes_with_root`, `alg:grass_trans_map`) | `inv_one_add_transpose_mul_self_mul_transpose`, `mul_sqrt_one_add_transpose_mul_self`, `neumann_series_not_summable_of_entry_two`, `orthMatrixQA`, `orthMatrixQA_action_center`, `qa_action_general_printed_ne`, `orthMatrixQAUnitary`, `grassmannTransitionMap_spec`, `alg5TransitionFrame_spec`, `alg5TransitionFrame_stale_perm_ne` |
| [`Grassmannian/DistanceFrechet.lean`](Papers/arxiv_2501_12678/Grassmannian/DistanceFrechet.lean) | §4.2, Alg. 1, App. C.1, C.3 & F.2 (`clm:when_transition`, `sec:geodesic_power_distribution`, `clm:grass_dist_0`, `clm:grass_dist_other`) | `grassmannDist_coordPerturb_center₀`, `grassmannDist_coordPerturb_shifted`, `coordPerturb_closer_to_center₀_iff`, `sq_chordalDist_eq_rank_sub_trace_mul`, `closer_to_center₀_of_sum_sq_lt_one`, `chordalDist_lt_permGraph_of_sum_sq_lt_one`, `counterexampleMatrixC1_closer_to_opposite_center`, `atlasFrechetIter_eq_mean`, `grassmannTrueMaxDist`, `rankOne_grassmannDist_eq_arccos`, `gr31_diameter_strictly_lt_grassmannMaxDist`, `gpdScale_antitoneOn_exponent` |
| [`PointCloud/QuadraticChart.lean`](Papers/arxiv_2501_12678/PointCloud/QuadraticChart.lean) | §5.1, §5.2.4, App. G.1–G.2 (`sec:smoothlyembedded`, `eqn:quad_form_general_body`, `sec:vector_transport`, `clm:lipschitz`) | `localCovMatrix_posSemidef`, `IsOrthogonalFrame`, `toFiniteOrthonormalFrame`, `quadChartApprox`, `hasFDerivAt_quadChartApprox`, `approxCrossChartVectorTransport`, `approxTransitionMap`, `injOn_affineProj_comp_graphMap`, `injOn_approxTransitionMap`, `injOn_approxTransitionMap_euclidean_of_lt_tan`, `approxTransitionMap_injOn_witness` |
| [`PointCloud/KernelBoundary.lean`](Papers/arxiv_2501_12678/PointCloud/KernelBoundary.lean) | §5.2.2, App. E.2 & G.3 (`sec:chart_boundaries`, `eqn:simplified_quartic`, `eqn:transition_boundary_klein`, `lem:quad_linear_vanish`) | `symmetrizeUpperTri`, `quadForm_symmetrizeUpperTri`, `quadKernel_deduction_chain`, `upperTriQuadFeature_dotProduct`, `paperFeatureMap_dotProduct_ne_quadKernel`, `quad_linear_vanish_of_isUnit_det`, `simplified_quartic_eq`, `transition_boundary_klein_eq` |
| [`PointCloud/NaiveDist.lean`](Papers/arxiv_2501_12678/PointCloud/NaiveDist.lean) | §5.2.3, §5.2.5, Algs. 6–7 & App. G.4 (`eqn:naive_approx_dist`, `alg:dense_graph`, `alg:riem_log`, `clm:naive_approx_dist`) | `naiveApproxDist`, `naiveA_sq_lt_naiveB`, `naiveApproxDist_eq_closed_form_pos`, `naiveApproxDist_eq_sqrt_of_quadCoeff_eq_zero`, `claim_g3a_paper_discriminant_neg_counterexample`, `claim_g3b_paper_div_by_zero_counterexample`, `denseSubgraphSimpleGraph`, `approxRiemLogPath_sameChart_eq_quasiEuclideanLog`, `approxRiemLogPath_flat_shifted_eq`, `alg7_line664_lookup_ne`, `alg7_line684_omitted_center_ne`, `alg7_line686_affine_accum_ne`, `alg7_line690_missing_dq_update_ne`, `alg7_line693_omitted_dq_ne` |
| [`PointCloud/CarlssonYao.lean`](Papers/arxiv_2501_12678/PointCloud/CarlssonYao.lean) | §5.3.1, App. D.2 & E.1 (`sec:high_contrast`, `app:bottleneck_heatmap`, `eqn:modified_yao`) | `carlssonPoly`, `carlssonPatchVec9`, `carlssonPoly_klein_periodicity`, `carlssonPolyKlein`, `continuous_carlssonPolyKlein`, `IsConvexPatch`, `strictConvexOn_carlssonPoly_zero_theta`, `aggregateBottleneckDist_triangle_of_metric`, `aggregateBijectionBottleneckDist`, `modifiedYaoVelocity`, `dotProduct_modifiedYaoVelocity` |

## Canonical Upstream Carriers Used

All declarations live inside `namespace Papers.arxiv_2501_12678` and interoperate with the repository's shared mathematical carriers:

- **Mathlib**: `SimpleGraph`, `OpenPartialHomeomorph`, `AffineSubspace`, `LinearMap.range Matrix.toEuclideanLin`, `IsManifold (𝓘(ℝ, E)) ∞ M`, `Bundle.RiemannianBundle`, `IsContMDiffRiemannianBundle`, `Equiv.Perm.permMatrix`, `Matrix.PosDef` / `PosSemidef`, `CFC.sqrt` / `Commute.cfcₙ_nnreal NNReal.sqrt`, `Real.arctan`, `Real.arccos`, `StrictConvexOn` / `StrictConcaveOn`, and `intervalIntegral`.
- **TauCeti**: `Bundle.ContMDiffRiemannianMetric.pullback`, `TauCeti.Manifold.riemannianExp`, `TauCeti.stiefel`, `TauCeti.finiteOrthonormalFrame`, `TauCeti.finiteGrassmannian.{graph, permGraph, starProjectionMap, projectorLocus, chordalDist, grassmannDist}`, `Submodule.directedProjectionGap`, `TauCeti.KleinBottle`, `TauCeti.MappingTorus`, and `TauCeti.circleInvHomeomorph`.
- **PaperLib**: `PaperLib.Analysis.InnerProductSpace.{SubspaceAngle, AscendingPrincipalAngle}` (`Submodule.maxPrincipalAngle`), `PaperLib.Analysis.Matrix.SingularSubspacePerturbation` (`Matrix.IsOrthonormalCols`), `PaperLib.LinearAlgebra.Matrix.{BorderedGram, StructuralPredicates}` (`Matrix.colProjMatrix`, `Matrix.IsOrthProjMatrix`), `PaperLib.Geometry.Metric.MengerEmbedding.Quadratic`, `PaperLib.Topology.Grassmannian.{GapMetric, GeodesicMetric}`, `PaperLib.Topology.Surface.KleinBottle.Basic`, `PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace` (`AlgebraicTopology.PlanarDiagramSpace`), and `PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance` (`AlgebraicTopology.bijectionBottleneckDist`).

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2501_12678'
lake exe axioms --module 'Papers.arxiv_2501_12678'
```
