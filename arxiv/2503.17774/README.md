# Tensor-based Homogeneous Polynomial Dynamical System Analysis from Data (`arXiv:2503.17774v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, tensor decomposition algorithms, complexity bounds, and benchmarks in *Tensor-based homogeneous polynomial dynamical system analysis from data* (`arXiv:2503.17774v1`). All declarations in `Papers/arxiv_2503_17774/` reside in `namespace Papers.arxiv_2503_17774` and are re-exported by `Papers/arxiv_2503_17774.lean`.

## Formalization Notes

The notes below record statement discrepancies and pseudocode formalization notes encountered while translating `manuscript.tex` (`arXiv:2503.17774v1`, compiled SIAM `siamart220329` numbering) into Lean 4, together with the repaired Lean formulations and compiling counterexamples in `namespace Papers.arxiv_2503_17774`.

---

### 1. Algorithms 1 & 2, Step 2 (`manuscript.tex:267, 299`, `arXiv:2503.17774v1`) — Singular-Value Pseudoinverse vs. Transpose

- **Source text (`arXiv:2503.17774v1`)**: After computing the compact SVD $\hat{\mathbf{X}}_0 = \hat{\mathbf{U}}_0 \hat{\boldsymbol{\Sigma}}_0 \hat{\mathbf{V}}_0^\top$ in Step 1, Step 2 of Algorithm 1 (line 267) and Step 2 of Algorithm 2 (line 299) write
  $$\mathbf{M} = \mathbf{X}_1 \hat{\mathbf{V}}_0 \hat{\boldsymbol{\Sigma}}_0^\top \hat{\mathbf{U}}_0^\top.$$
- **Note**: As derived in Proposition 3.2 (lines 236–238, formula on line 237), recovering $\mathbf{A}_{(k)}$ via the Moore–Penrose pseudoinverse $\hat{\mathbf{X}}_0^+ = \hat{\mathbf{V}}_0 \hat{\boldsymbol{\Sigma}}_0^+ \hat{\mathbf{U}}_0^\top$ requires the reciprocal diagonal $\hat{\boldsymbol{\Sigma}}_0^+$ rather than the transpose $\hat{\boldsymbol{\Sigma}}_0^\top$; whenever any nonzero singular value differs from $1$, $\hat{\boldsymbol{\Sigma}}_0^\top \neq \hat{\boldsymbol{\Sigma}}_0^+$.
- **Formalization & counterexample**:
  - Amended in `alg1ReconstructTTD` / `alg1_ttd_exact_reconstruction` and `alg2ReconstructHTD` / `alg2_htd_exact_reconstruction` (`Papers/arxiv_2503_17774/TensorIdentification.lean`) using `(Matrix.diagonal σ₀).pinv`.
  - Certified on a non-degenerate two-dimensional third-order (`n = 2, k = 3, d = 2`) almost-symmetric HPDS satisfying $\mathrm{rank}(\hat{\mathbf{X}}_0) = \binom{3}{2} = 3$ in `erratum_alg1_alg2_sigma_transpose_counterexample` (`Papers/arxiv_2503_17774/TensorIdentification.lean`), where $\mathbf{X}_1 \mathbf{V}_0 \boldsymbol{\Sigma}_0^\top \mathbf{U}_0^\top \neq \mathbf{A}_{(3)}$ while $\mathbf{X}_1 \mathbf{V}_0 \boldsymbol{\Sigma}_0^+ \mathbf{U}_0^\top = \mathbf{A}_{(3)}$.

---

### 2. Algorithm 2, Step 9 (`manuscript.tex:306`, `arXiv:2503.17774v1`) — Node Unfolding $\mathbf{M}_{\mathcal{Q}}$ vs. Last-Mode Unfolding $\mathbf{M}$

- **Source text (`arXiv:2503.17774v1`)**: In the bottom-up HTD loop of Algorithm 2, Step 8 (line 305) forms the node unfolding $\mathbf{M}_{\mathcal{Q}}$ of $\mathscr{M} = \mathrm{reshape}(\mathbf{M}, [n, n, \dots, n])$, Step 9 (line 306) writes
  $$\text{Compute compact SVD } \mathbf{M} = \mathbf{U}_{\mathcal{Q}} \boldsymbol{\Sigma}_{\mathcal{Q}} \mathbf{V}_{\mathcal{Q}}^\top,$$
  Step 10 (line 307) obtains child nodes $\mathcal{Q}_l$ and $\mathcal{Q}_r$, and Step 11 (line 308) writes $\mathbf{G}_{\mathcal{Q}} = (\mathbf{U}_{\mathcal{Q}_l}^\top \otimes \mathbf{U}_{\mathcal{Q}_r}^\top)\mathbf{U}_{\mathcal{Q}}$.
- **Note**: At an internal node $\mathcal{Q}$ combining mode subset $\mathcal{Q}_l \cup \mathcal{Q}_r$, $\mathbf{U}_{\mathcal{Q}_l}^\top \otimes \mathbf{U}_{\mathcal{Q}_r}^\top$ has $n^{|\mathcal{Q}|}$ columns, whereas the last-mode unfolding $\mathbf{M} = \mathbf{A}_{(k)}$ has $n$ rows (so for $|\mathcal{Q}| \ge 2$ and $n \ge 2$, $(\mathbf{U}_{\mathcal{Q}_l}^\top \otimes \mathbf{U}_{\mathcal{Q}_r}^\top) \mathbf{U}_{\mathcal{Q}}$ has mismatched inner dimensions $n^{|\mathcal{Q}|} \neq n$, and $\mathrm{rank}(\mathbf{M}_{\mathcal{Q}})$ can strictly exceed $\mathrm{rank}(\mathbf{M}) \le n$). Step 9 is intended to take the compact SVD of the node unfolding $\mathbf{M}_{\mathcal{Q}}$ constructed in Step 8.
- **Formalization & counterexample**:
  - Amended in `alg2SubtreeRanks`, `exactHTDOfAlmostSymm`, `alg2ReconstructHTD`, and `alg2_htd_exact_reconstruction` (`Papers/arxiv_2503_17774/TensorIdentification.lean`), taking the compact SVD of `nodeMatricize 𝓜 (t.subtree w)` at each internal node while sharing `alg2SharedLeafBasis` across all $k - 1$ input leaves ($U_1 = \dots = U_{k-1}$).
  - Certified on `n = 2` (`HTDTree 3`, `HTDTree 4`, and `erratumAlg2Step9Tensor : CubicOrderTensor 4 2`) in `erratum_alg2_step9_unfolding_counterexample` (`Papers/arxiv_2503_17774/TensorIdentification.lean`), proving both $n^{|\{1,2\}|} = 4 \neq 2 = n$ and $\mathrm{rank}(\mathbf{M}_{\{1,2\}}) = 3 > 2 = \mathrm{rank}(\mathbf{M})$ for an almost-symmetric tensor.

---

### 3. Proposition 3.3 (`manuscript.tex:360–380`, `arXiv:2503.17774v1`) — Input-Output Identifiability up to $\mathrm{GL}_n(\mathbb{R})$ State-Space Similarity Gauge

- **Source text (`arXiv:2503.17774v1`)**: Proposition 3.3 states that input-output data $(\mathbf{U}_0, \mathbf{Y}_0)$ is sufficient for identifying the input-output HPDS (Eq. (3.4), with $l \ge n$ and known initial state $\mathbf{x}(0)$ on line 323) if and only if $\mathrm{rank}(\mathbf{Y}_0) = n$ and $\mathrm{rank}[\hat{\mathbf{X}}_0; \mathbf{U}_0] = \binom{n + k - 2}{k - 1} + m$ (Eq. (3.6)). (In the proof on line 369, $\mathbf{U} \in \mathbb{R}^{m \times n}$ is also a minor dimension typo for $\mathbf{U} \in \mathbb{R}^{l \times n}$.)
- **Note**: Because $\mathbf{Y}_0 = \mathbf{C}_0 \mathbf{X} = (\mathbf{C}_0 \mathbf{P}^{-1})(\mathbf{P} \mathbf{X})$ for every invertible coordinate transformation $\mathbf{P} \in \mathrm{GL}_n(\mathbb{R})$, output measurements $(\mathbf{U}_0, \mathbf{Y}_0)$ — even with $l \ge n$, full ranks in Eq. (3.6), and a fixed known initial state $\mathbf{x}(0)$ satisfying $\mathbf{P} \mathbf{x}(0) = \mathbf{x}(0)$ when $n \ge 2$ — identify $(\mathbf{C}, \mathbf{X})$ uniquely up to a unique similarity transformation $\mathbf{P} \in \mathrm{GL}_n(\mathbb{R})$ ($\tilde{\mathbf{C}} = \mathbf{C}_0 \mathbf{P}^{-1}$, $\tilde{\mathbf{X}} = \mathbf{P} \mathbf{X}$, $\tilde{\mathbf{A}}_{(k)} = \mathbf{P} \mathbf{A}_{(k)} (\mathbf{P}^{-1})^{\otimes (k-1)}$, $\tilde{\mathbf{B}} = \mathbf{P} \mathbf{B}$), and uniquely identify $(\mathscr{A}, \mathbf{B})$ once the state trajectory $\mathbf{X}$ is fixed.
- **Formalization & counterexample**:
  - Formalized in `prop_3_5_output_gauge_iff`, `prop_3_5_state_input_iff`, `prop_3_5_iosysid`, and `rank_vertStack_gauge_invariant` (`Papers/arxiv_2503_17774/InputOutputIdentification.lean`).
  - Certified on a two-dimensional quadratic (`n = 2, l = 2 ≥ n, m = 1, k = 3, d = 2, τ = 2 > 0`) single-trajectory example in `erratum_prop_3_5_gauge_counterexample` (`Papers/arxiv_2503_17774/InputOutputIdentification.lean`), exhibiting two realizations $(\mathscr{A}_0, \mathbf{B}_0, \mathbf{C}_0, \mathbf{X}_{\mathrm{full}})$ and $(\mathscr{A}_1, \mathbf{B}_1, \mathbf{C}_1, \mathbf{X}_{\mathrm{alt}})$ with identical input/output matrices $(\mathbf{U}_0, \mathbf{Y}_{\mathrm{full}})$, identical initial state $\mathbf{x}(0) = (1, 0)^\top$, $\mathrm{rank}(\mathbf{Y}_{\mathrm{full}}) = 2$, and $\mathrm{rank}[\hat{\mathbf{X}}_0; \mathbf{U}_0] = 4$, yet $\mathscr{A}_1 \neq \mathscr{A}_0$, $\mathbf{B}_1 \neq \mathbf{B}_0$, and $\mathbf{C}_1 \neq \mathbf{C}_0$.

---

### 4. Proposition 3.4 (`manuscript.tex:384–389`, `arXiv:2503.17774v1`) — Finite-Difference Shift, Step-Size Scaling, Block Stacking, and SVD Gauge

- **Source text (`arXiv:2503.17774v1`)**: Proposition 3.4 states that from the compact SVDs $\mathbf{Y}_0 = \mathbf{U} \boldsymbol{\Sigma} \mathbf{V}^\top$ (setting $\tilde{\mathbf{X}} = \boldsymbol{\Sigma} \mathbf{V}^\top$) and $[\hat{\mathbf{X}}_0 \ \mathbf{U}_0]^\top = \mathbf{U}_1 \boldsymbol{\Sigma}_1 \mathbf{V}_1^\top$, one obtains $\mathbf{C} = \mathbf{U}$, $\mathbf{A}_{(k)} = \mathbf{X}_1 \mathbf{T}_1$, and $\mathbf{B} = \mathbf{X}_1 \mathbf{T}_2$, where $[\mathbf{T}_1 \ \mathbf{T}_2] = \mathbf{V}_1 \boldsymbol{\Sigma}_1^+ \mathbf{U}_1^\top$.
- **Note**: Under the finite-difference state relation $\mathbf{X}_1 - \mathbf{X}_0 = \tau \mathbf{A}_{(k)} \hat{\mathbf{X}}_0 + \mathbf{B} \mathbf{U}_0$ (lines 348 and 371):
  1. Recovering the drift and input blocks requires subtracting $\mathbf{X}_0$ and dividing the drift term by $\tau \neq 0$, i.e., $\tau^{-1}(\tilde{\mathbf{X}}_1 - \tilde{\mathbf{X}}_0)\mathbf{T}_1$ and $(\tilde{\mathbf{X}}_1 - \tilde{\mathbf{X}}_0)\mathbf{T}_2$.
  2. The stacked regressor matrix is the vertical stack $[\hat{\tilde{\mathbf{X}}}_0; \mathbf{U}_0] \in \mathbb{R}^{(n^{k-1} + m) \times (T - 1)}$; given the compact SVD $[\hat{\tilde{\mathbf{X}}}_0; \mathbf{U}_0]^\top = \mathbf{U}_1 \boldsymbol{\Sigma}_1 \mathbf{V}_1^\top$, the right pseudoinverse $[\mathbf{T}_1 \ \mathbf{T}_2] = [\hat{\tilde{\mathbf{X}}}_0; \mathbf{U}_0]^+$ equals $\mathbf{U}_1 \boldsymbol{\Sigma}_1^+ \mathbf{V}_1^\top$ (since $(M^\top)^+ = (M^+)^\top$).
  3. Because $\tilde{\mathbf{X}} = \boldsymbol{\Sigma} \mathbf{V}^\top = \mathbf{P} \mathbf{X}$ with $\mathbf{P} = \mathbf{U}^\top \mathbf{C}_0 \in \mathrm{GL}_n(\mathbb{R})$, the reconstructed triple $(\mathbf{U}, \mathbf{A}_{\mathrm{rec}}, \mathbf{B}_{\mathrm{rec}})$ equals $(\mathbf{C}_0 \mathbf{P}^{-1}, \mathbf{P} \mathbf{A}_{(k)} (\mathbf{P}^{-1})^{\otimes (k-1)}, \mathbf{P} \mathbf{B}_0)$.
- **Formalization & counterexample**:
  - Amended in `prop_3_6_repaired` (`Papers/arxiv_2503_17774/InputOutputIdentification.lean`).
  - Certified on non-zero parameters ($\tau > 0, \mathscr{A}_0 \neq 0, \mathbf{B}_0 \neq 0$, full output and stacked ranks, even when $\mathbf{P} = \mathbf{I}$) in `erratum_prop_3_6_counterexample` (`Papers/arxiv_2503_17774/InputOutputIdentification.lean`).

---

### 5. Definition 4.6 (`manuscript.tex:586–588`, `arXiv:2503.17774v1`) — "$V$-Indistinguishable" vs. "$V$-Distinguishable" in Local Weak Observability

- **Source text (`arXiv:2503.17774v1`)**: After defining two points $\mathbf{x}_0, \mathbf{x}_1 \in M$ to be *$U$-distinguishable* when trajectories in $U$ yield distinct outputs $\mathbf{C}\mathbf{x}_0(t) \neq \mathbf{C}\mathbf{x}_1(t)$ at some time $t \in [0, T]$ (Definition 4.5, lines 582–584), Definition 4.6 (lines 586–588) states that the system is *locally weakly observable at $\mathbf{x}_0 \in M$* if there exists an open neighborhood $U$ of $\mathbf{x}_0$ such that for every open neighborhood $V \subseteq U$ of $\mathbf{x}_0$, "the set of $V$-distinguishable points from $\mathbf{x}_0$ consists only of $\mathbf{x}_0$ itself."
- **Note**: By uniqueness of local trajectories for $C^1$ autonomous ODEs, $\mathbf{x}_0$ is never $V$-distinguishable from itself (`not_isHPDSUDistinguishable_self`), so the set of $V$-distinguishable points from $\mathbf{x}_0$ never contains $\mathbf{x}_0$ and can never equal $\{\mathbf{x}_0\}$ (`not_paperLiteralLocallyWeaklyObservableAt`). Following the cited source R. Hermann and A. J. Krener, *IEEE Trans. Automat. Control* **22** (1977), Definition 2.2, p. 729, the intended condition is that the set of *$V$-indistinguishable* points from $\mathbf{x}_0$ equals $\{\mathbf{x}_0\}$, matching the proof and conclusion of Proposition 4.7.
- **Formalization & counterexample**:
  - Amended in `IsHPDSUIndistinguishable` and `IsHPDSLocallyWeaklyObservableAt` (`Papers/arxiv_2503_17774/Observability.lean`, built on `Dynamics.IsLocallyWeaklyObservableAt` in `PaperLib/Optimization/PolynomialControl/Observability.lean`).
  - Certified in `erratum_def_4_8_vacuous_counterexample` (`Papers/arxiv_2503_17774/Observability.lean`) both for arbitrary state dimension $n \ge 1$ and on the complete planar fourth-order (`n = 2, k = 4`) almost-symmetric rotational HPDS `cubicRotationalTensor`, where `paperLiteralLocallyWeaklyObservableAt` is `False` at every state while `IsHPDSLocallyWeaklyObservableAt` holds on the open dense domain $\mathbb{R}^2 \setminus \{0\}$.

---

### 6. Corollary 4.9, Algorithm A.2 & Remarks 5 & 6 (`manuscript.tex:683–685, 698, 729–731, 822, 827, 835`, `arXiv:2503.17774v1`) — Indexing, Tree-Contraction Order, and Complexity Notes

- **Corollary 4.9 trailing factor count (`manuscript.tex:698`)**: In the last block row of $\mathbf{O}_{\mathrm{HTD}}(\mathbf{x})$, the summation upper limit is written $(n - 1)k - 2n + 3$ while the trailing brace count over the $\mathbf{x}$ arguments of $J_{n-1}$ is written `\stackrel{nk-2n+1-q}{\dots}` (evaluating $jk - 2j + 1 - q$ at $j = n$ instead of $j = n - 1$). Consistent with the summation limit on the same line, Proposition 4.7 (line 615), Corollary 4.8 (line 647), and the proof of Corollary 4.9 (lines 722–724), `obsMatrixHTD` and `cor_4_12_htd_observability` (`Papers/arxiv_2503_17774/TensorObservability.lean`) use the $(n - 1)k - 2(n - 1) + 1 = (n - 1)k - 2n + 3$ slot count (`(n - 1)k - 2n + 3 - q` trailing $\mathbf{x}$ slots).
- **Algorithm A.2 child order, root reshape, and `return` placement (`manuscript.tex:822, 825–827, 835, 838`)**: Lines 822 and 835 write $\mathbf{U}_{\mathcal{Q}} = (\mathbf{U}_{\mathcal{Q}_r} \otimes \mathbf{U}_{\mathcal{Q}_l})\mathbf{G}_{\mathcal{Q}}$ (reversing the child order relative to $\mathbf{U}_{\mathcal{Q}} = (\mathbf{U}_{\mathcal{Q}_l} \otimes \mathbf{U}_{\mathcal{Q}_r})\mathbf{G}_{\mathcal{Q}}$ in Eq. (2.2), lines 179–181, and Algorithm 2 Step 11, line 308) alongside column-major `reshape(..., [n, length/n])`, and line 827 places `\Return J_j(x)` outside `\EndIf` (which would terminate the $j \ge 2$ branch prematurely). In `Papers/arxiv_2503_17774/TensorObservability.lean`, `htdMatNodeContract`, `htdRootReshape`, `htdMergeMatWindow`, and `htdRecursiveJ` contract children in the native $(\mathbf{U}_{\mathcal{Q}_l} \otimes \mathbf{U}_{\mathcal{Q}_r})\mathbf{G}_{\mathcal{Q}}$ order of `ExactHTD`, select row-major vs. column-major root reshape via `htdLastPrecedesSlot` so `obsMatrixHTD_eq_obsMatrixTensor` holds over **every** valid dimension tree `HTDTree (d + 1)`, and place the base-case return inside the $j = 1$ branch.
- **Remarks 5 & 6 readout multiplication term (`manuscript.tex:684, 730`)**: Left-multiplying $\mathbf{C} \in \mathbb{R}^{l \times n}$ against all $n - 1$ nonlinear $n \times n$ Jacobian blocks uses $(n - 1) l n^2$ scalar multiplications. Both the unrestricted bound $\mathcal{O}(k^n n^{n+1} r^p + (n - 1) l n^2)$ for arbitrary $(l, n)$ and its absorption into $\mathcal{O}(k^n n^{n+1} r^p + l n^2)$ ($p \in \{2, 3\}$) when $l \le n$ are proved in `remark_4_11_ttd_observability_ops` and `remark_4_13_htd_observability_ops` (`Papers/arxiv_2503_17774/TensorObservability.lean`).

## Source & Attribution

- **Title**: *Tensor-based homogeneous polynomial dynamical system analysis from data*
- **Author(s)**: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei, Shenghan Mei, Can Chen
- **Copyright**: Copyright © 2025 Xin Mao, Anqi Dong, Ziqin He, Yidan Mei, Shenghan Mei, Can Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17774 (`arXiv:2503.17774v1`, submitted 2025-03-22); arXiv `math.DS` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Section 2 & Section 3.2 representations**: ordered Kronecker and Khatri–Rao products, symmetric and almost-symmetric order-$k$ tensors, tensor vectorization/matricization, exact tensor-train (TTD) and hierarchical Tucker (HTD) decompositions with optimal rank existence, TTD/HTD homogeneous polynomial dynamical system (HPDS) drift equivalence, and parameter-storage bounds (`Preliminaries.lean`, `PreliminariesHTD.lean`).
- **Section 3 (Data-driven system identification)**: combinatorial almost-symmetric column dimension $\binom{n + k - 2}{k - 1}$, autonomous HPDS identifiability and $k = 2$ Willems specialization, compact-SVD autonomous recovery, right-to-left TTD and bottom-up shared-leaf HTD identification algorithms, input-output identifiability up to $\mathrm{GL}_n(\mathbb{R})$ state-space similarity gauge, repaired compact-SVD input-output parameter recovery, and noisy Frobenius least-squares regression with TTD/HTD extension (`AutonomousIdentification.lean`, `TensorIdentification.lean`, `InputOutputIdentification.lean`).
- **Section 4.1 (Controllability)**: linear controllability ($k = 2$, `prop_4_2_kalman_reduction`), controllability flop bounds (`remark_4_4_ttd_controllability_ops`, `remark_4_6_htd_controllability_ops`), even-degree sharpness (`even_degree_full_rank_not_stronglyControllable`), and odd-degree nonlinear controllability (`prop_4_2_controllability`, `cor_4_3_ttd_controllability`, `alg3_ttd_controllability_iff`, `cor_4_5_htd_controllability`, `alg4_htd_controllability_iff`, `benchNonSymmCubic_controllable_all_formats`, applying Theorem 2 of Jurdjevic and Kupka, *Math. Ann.* **272** (1985), 361–368, from `PaperLib/Optimization/PolynomialControl/JurdjevicKupka.lean`) (`Controllability.lean`).
- **Section 4.2 & Appendix A (Observability)**: $U$-distinguishability, Hermann–Krener local weak observability, Kronecker-sum Jacobians, full-tensor observability rank equivalence and $k = 2$ Kalman observability reduction, TTD and HTD recursive Jacobian window-merging algorithms (`RecursiveJ`), TTD/HTD observability rank equivalences, and arithmetic operation-count bounds (`Observability.lean`, `TensorObservability.lean`).
- **Empirical simulation section (Section 5)**: Section 5 reports MATLAB R2023b wall-clock runtime and random-tensor parameter-count plots without additional theorem statements; the corresponding storage and arithmetic operation-count bounds are proved analytically in `Preliminaries.lean`, `PreliminariesHTD.lean`, `Controllability.lean`, and `TensorObservability.lean`.
- **Statement discrepancies and formalization notes**: documented with compiling counterexamples in `## Formalization Notes`.

## Shared Mathematical Carriers & Foundations

- **Upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers**:
  - `PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank` (`TensorTrain.TTDecomposition`)
  - `PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD` (`Matrix.IsUnitaryReducedSVD`, `Matrix.exists_unitary_reduced_svd`)
  - `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` (`Matrix.pinv`, Moore–Penrose pseudoinverse identities)
  - `PaperLib.Optimization.Control.Controllability.Basic` and `ContinuousGramian` (`Matrix.IsControllable`, `Matrix.controllabilityMatrix`, `Matrix.reachableSubmodule`)
  - `PaperLib.LinearAlgebra.KalmanObservability.Decomposition` (`Matrix.IsObservable`, `Matrix.observabilityMatrix`)
  - `PaperLib.Optimization.FeedbackLinearization.Basic` (`Dynamics.lieDeriv`, `Dynamics.iteratedLieDeriv`)
  - `TauCeti.Analysis.Matrix.Frobenius` and `TauCeti.LinearAlgebra.Matrix.Rank`
- **Reusable polynomial control modules in `PaperLib/Optimization/PolynomialControl/`**:
  - `PaperLib/Optimization/PolynomialControl/Basic.lean`: input-symmetric homogeneous polynomial vector fields, iterated origin Lie brackets with constant control fields, recursive polynomial reachable submodules `Dynamics.polyReachableSubmodule`, strong ODE controllability `Dynamics.IsStronglyControllable`, and Lie-algebraic necessity for controllability under standard Lean axioms.
  - `PaperLib/Optimization/PolynomialControl/JurdjevicKupka.lean`: Jurdjevic–Kupka odd-degree polynomial controllability megatheorem, linear $p = 1$ equivalence with `Matrix.IsControllable`, and quadratic ($p = 2$) sharpness under standard Lean axioms.
  - `PaperLib/Optimization/PolynomialControl/Observability.lean`: autonomous ODE completeness, $U$-distinguishability and $U$-indistinguishability, Hermann–Krener local weak observability `Dynamics.IsLocallyWeaklyObservableAt`, the nonlinear Lie-derivative observability matrix `Dynamics.nonlinearObsMatrix`, open-dense full-rank equivalence `Dynamics.isLocallyWeaklyObservable_openDense_iff_rank`, linear Kalman specialization, and the planar cubic rotational oscillator benchmark under standard Lean axioms.

## Source-to-Lean Correspondence (`arXiv:2503.17774v1`)

| Source item (`manuscript.tex`) | Module | Primary Lean declarations (`Papers.arxiv_2503_17774`) |
|:--- |:--- |:--- |
| Sec. 2.1–2.4: Kronecker, Khatri–Rao, tensors, TTD (Eq. (2.1)) | `Preliminaries.lean` | `kroneckerMat`, `kroneckerVecPow`, `khatriRaoPow`, `OrderTensor`, `CubicOrderTensor`, `IsSymmetricTensor`, `IsAlmostSymmetric`, `lastModeMatricize`, `ExactTTD`, `exists_exactTTD_optimalRanks` |
| Sec. 2.5: Hierarchical Tucker decomposition (Eq. (2.2)) | `PreliminariesHTD.lean` | `HTDTree`, `HTDFactors`, `ExactHTD`, `nodeMatricize`, `optimalHTDRanks`, `exists_exactHTD_optimalRanks` |
| Sec. 2.6: Autonomous & input-output HPDS (Eqs. (2.3)–(2.4)) | `Preliminaries.lean` | `hpdsMultilinear`, `hpdsDrift`, `hpdsDrift_eq_lastModeMatricize_mulVec` |
| Prop. 3.1 & $k = 2$ Willems reduction | `AutonomousIdentification.lean` | `almostSymmColDim`, `almostSymmColDim_eq_choose`, `prop_3_1_ausysid`, `prop_3_1_linear_willems` |
| Prop. 3.2 (SVD autonomous reconstruction) | `AutonomousIdentification.lean` | `pinv_eq_of_isUnitaryReducedSVD`, `isAlmostSymmMatrix_svdReconstruct`, `prop_3_2_auconstruct` |
| Eq. (3.2) & Remark 1 (TTD drift & storage) | `Preliminaries.lean` | `ttdHpdsDrift`, `ttdHpdsDrift_eq_hpdsDrift`, `ttdStorageCount_le` |
| Alg. 1 (TTD identification) | `TensorIdentification.lean` | `exactTTDOfLastModeMat`, `alg1ReconstructTTD`, `alg1_ttd_exact_reconstruction` |
| Eq. (3.3) & Remark 2 (HTD drift & storage) | `PreliminariesHTD.lean` | `htdHpdsDrift`, `htdHpdsDrift_eq_hpdsDrift`, `htdStorageCount_le`, `htdStorageCount_le_clog` |
| Alg. 2 (HTD identification) | `TensorIdentification.lean` | `alg2SharedLeafBasis`, `exactHTDOfAlmostSymm`, `alg2ReconstructHTD`, `alg2_htd_exact_reconstruction` |
| Prop. 3.3 (input-output identifiability) | `InputOutputIdentification.lean` | `prop_3_5_output_gauge_iff`, `prop_3_5_state_input_iff`, `prop_3_5_iosysid`, `rank_vertStack_gauge_invariant` |
| Prop. 3.4 (SVD input-output reconstruction) | `InputOutputIdentification.lean` | `prop_3_6_repaired` |
| Noisy Frobenius regression (Eq. (3.7)) & TTD/HTD extension | `InputOutputIdentification.lean` | `ioFrobeniusLoss`, `noisyLSDriftTensor`, `noisyLS_is_global_minimizer`, `noisyLS_unique_minimizer_iff`, `noisyLS_ttd_htd_extension` |
| Def. 4.1, Prop. 4.2 & $k = 2$ Kalman reduction | `Controllability.lean` | `HpdsIsStronglyControllable`, `controllabilityMatrixFull`, `prop_4_2_controllability`, `prop_4_2_kalman_reduction` |
| Cor. 4.3, Remark 3 & Alg. 3 | `Controllability.lean` | `controllabilityMatrixTTD`, `alg3TTDControllability`, `cor_4_3_ttd_controllability`, `alg3_ttd_controllability_iff`, `remark_4_4_ttd_controllability_ops` |
| Cor. 4.4, Remark 4 & Alg. 4 | `Controllability.lean` | `controllabilityMatrixHTD`, `alg4HTDControllability`, `cor_4_5_htd_controllability`, `alg4_htd_controllability_iff`, `remark_4_6_htd_controllability_ops` |
| Defs. 4.5–4.6, Prop. 4.7 & $k = 2$ Kalman reduction | `Observability.lean` | `IsHPDSUDistinguishable`, `IsHPDSLocallyWeaklyObservableAt`, `obsMatrixTensor`, `prop_4_9_observability`, `prop_4_9_linear_iff_isObservable` |
| Cor. 4.8, Remark 5 & Alg. A.1 | `TensorObservability.lean` | `ttdRecursiveJ`, `obsMatrixTTD`, `cor_4_10_ttd_observability`, `remark_4_11_ttd_observability_ops` |
| Cor. 4.9, Remark 6 & Alg. A.2 | `TensorObservability.lean` | `htdRecursiveJ`, `obsMatrixHTD`, `cor_4_12_htd_observability`, `remark_4_13_htd_observability_ops` |

## Intended-Domain Non-Vacuity Benchmarks

- **System identification (`benchCubicHPDS_identifiable`, `InputOutputIdentification.lean`)**: fourth-order (`n = 2, k = 4, d = 3`) almost-symmetric non-symmetric cubic HPDS `sysidBenchCubicTensor` and four-sample matrix `sysidBenchSampleMat` achieving full rank $\mathrm{rank}(\hat{X}_0) = \binom{4}{3} = 4$, certifying unique identification and exact full-tensor, TTD, and balanced-tree HTD recovery.
- **Controllability & even-degree sharpness (`benchNonSymmCubic_controllable_all_formats` and `even_degree_full_rank_not_stronglyControllable`, `Controllability.lean`)**: fourth-order (`n = 2, k = 4, d = 3`) almost-symmetric non-symmetric HPDS verified strongly controllable across full-tensor, TTD, and HTD criteria, paired with a third-order (`n = 2, k = 3, d = 2`) even-degree HPDS whose controllability matrix has full rank $2$ yet fails strong controllability.
- **Observability (`cubicRotational_observable_all_formats`, `TensorObservability.lean`)**: complete fourth-order (`n = 2, k = 4, d = 3`) almost-symmetric non-symmetric rotational HPDS `cubicRotationalTensor` verified to satisfy `obsMatrixTTD = obsMatrixHTD = obsMatrixTensor`, full rank $2$ on the open dense domain $\mathbb{R}^2 \setminus \{0\}$, and local weak observability across full-tensor, TTD, and HTD representations.
