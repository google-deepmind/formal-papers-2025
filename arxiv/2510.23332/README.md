# Quadratic Truncated Random Return in Distributional LQR (`arXiv:2510.23332v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ruyi Teng, Dan Wang, Wei Chen, and Yulong Gao, *Quadratic Truncated Random Return in Distributional LQR: Positive Definiteness, Density, and Log-Concavity*, `arXiv:2510.23332v1` (2025-10-27), compiled from `main.tex` (with `Sec/intro.tex`, `Sec/problem.tex`, `Sec/main-results.tex`, `Sec/example.tex`, `Sec/conclusion.tex`).

## Formalization Notes

All claims recorded below concern compiled LaTeX in `arXiv:2510.23332v1` under all standing paper assumptions ($Q \succ 0$, $R \succ 0$, $\gamma \in (0, 1)$, $\|A_K\| < 1$, and $P = Q_K + \gamma A_K^\top P A_K$). Every counterexample theorem below is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2510_23332`, alongside sharp amended theorems proving the full intended results.

---

### 1. Lower Eigenvalue Bound in Theorem 3.1 (`The:posdef` (ii))

- **Location**: `Sec/main-results.tex:71` (`arXiv:2510.23332v1`).
- **Compiled statement**: Under Assumption 3.1,
  $$\min_{i=1,\dots,N} \gamma^i \|P\| (1 - \phi_i) \;\le\; \lambda(H_N) \;\le\; \max_{i=1,\dots,N} \gamma^i \|P\| (1 + \phi_i).$$
- **Note**: Using $\Psi = \mathrm{diag}(P^{1/2}, \dots, P^{1/2})$ and $H_N = \Psi \hat{H}_N \Psi$, Ostrowski's congruence theorem gives
  $$\lambda_{\min}(P)\,\lambda_{\min}(\hat{H}_N) \;\le\; \lambda_{\min}(H_N) \qquad\text{and}\qquad \lambda_{\max}(H_N) \;\le\; \|P\|\,\lambda_{\max}(\hat{H}_N).$$
  Thus the upper bound holds as written (`Papers.arxiv_2510_23332.eigenvalues_blockH_le`), whereas replacing $\lambda_{\min}(P)$ by $\|P\|$ in the lower bound fails whenever $\lambda_{\min}(P) < \|P\|$.
- **Formal counterexample**: `Papers.arxiv_2510_23332.the_posdef_lower_bound_disproof` in [`QuadraticAndPosDef.lean`](Papers/arxiv_2510_23332/QuadraticAndPosDef.lean) constructs an explicit $n = p = 2, N = 2$ system with $A = B = K = 0$, $Q = P = \mathrm{diag}(1, 4)$, $R = I_2$, $\gamma = 1/2$, satisfying all standing and `AssumptionPhi` hypotheses ($\bar{\lambda} = 0$, $\phi_i = 0$), for which $\lambda_{\min}(H_2) \le 1/4 < 1 = \min_{i \in \{1,2\}} \gamma^i \|P\| (1 - \phi_i)$.
- **Formalization**: `Papers.arxiv_2510_23332.le_eigenvalues_blockH` proves the exact lower bound
  $$\min_{i=1,\dots,N} \gamma^i \lambda_{\min}(P)(1 - \phi_i) \;\le\; \lambda(H_N).$$
- **Minor proof typography**: Line `104` of `Sec/main-results.tex` prints $\gamma^i \hat{A}_K^{j-i}$ instead of $\gamma^i \hat{A}_K^{i-j}$ for $i > j$, and line `112` sums $j=1,\dots,i-1$ inside the $i$-indexed dominance formula; the formalized definitions (`blockHBlock`, `scaledBlockHBlock`, `phiTerm`) use the consistent $(i-j)$ and $(j-i)$ exponents matching Eq. (14).

---

### 2. Intermediate Proof Steps in Proposition 3.3 (`The:density`)

- **Location**: `Sec/main-results.tex:208,216,239` (`arXiv:2510.23332v1`).
- **Note**: Because the statement of Proposition 3.3 leaves $\eta$ and $d$ existential/unspecified ("depend on $H_N$, $L_N$, and $c$"), the proposition statement holds literally when $d = 0$ (`Papers.arxiv_2510_23332.quadReturnForm_eq_paper_eq197_of_d_zero`) and in full generality with the corrected parameters below (`hasLaw_truncatedReturn_eq_const_add_sum_sq`). However, three intermediate equalities in the proof (`Sec/main-results.tex:208-239`) fail whenever $L_N \ne 0$:
  1. Line `208` writes $S(Z) = Z^\top H_N Z + L_N^\top Z + c$ (omitting the factor of $2$ in $2 L_N^\top Z$ from `Sec/main-results.tex:8`), which disagrees with $(Z + d)^\top H_N (Z + d) + (c - d^\top H_N d)$ for $d = \frac{1}{2} H_N^{-1} L_N$.
  2. Line `216` substitutes $F = Z + d = \Sigma_Z^{1/2}(W + d)$ where $W = \Sigma_Z^{-1/2}(F - d)$, which instead equals $Z + \Sigma_Z^{1/2} d \ne Z + d$ whenever $\Sigma_Z \ne I$ and $d \ne 0$.
  3. Line `239` sets $\eta = -\Lambda^{-1} \zeta$ where $\zeta^\top = d^\top \Sigma_Z^{1/2} H_N \Sigma_Z^{1/2} U$ and $d = \frac{1}{2} H_N^{-1} L_N$; substituting this $\eta$ and $d$ into the displayed formula of Proposition 3.3 gives a distribution differing from that of $G_N^K(x)$.
- **Formal counterexample**: `Papers.arxiv_2510_23332.the_density_proof_formula_disproof` in [`GaussianDensity.lean`](Papers/arxiv_2510_23332/GaussianDensity.lean) verifies all three discrepancies simultaneously on a 1-dimensional system ($N = 1$, $A = [[1/2]]$, $B = K = 0$, $Q = R = [[1]]$, $\gamma = 1/2$, $P = [[8/7]]$, $x = [1]$, $\Sigma = [[4]]$) satisfying all standing and local hypotheses: the literal proof formula is bounded below by $31/28$ almost surely while $\mathbb{P}(G_1^K(x) < 54/49) > 0$.
- **Formalization**: Direct orthogonal diagonalization of $\Gamma = \Sigma_Z^{1/2} H_N \Sigma_Z^{1/2} = U \Lambda U^\top$ gives $\eta_i = (U^\top \Sigma_Z^{1/2} L_N)_i / \lambda_i$ (`gaussianQuadShift`) and $c_0 = x^\top P x - \eta^\top \Lambda \eta$ (`gaussianQuadConstShift`), yielding $G_N^K(x) = c_0 + \sum_{i=1}^{Nn} \lambda_i (Y_i + \eta_i)^2$ (`quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq`, `hasLaw_truncatedReturn_eq_const_add_sum_sq`).

---

### 3. Ruben Recurrence Formulas and Missing Shift in Corollary 3.1

- **Location**: `Sec/main-results.tex:246-266` (`arXiv:2510.23332v1`).
- **Compiled formulas**: Corollary 3.1 defines
  $$f_G(g) = \sum_{k=0}^\infty a_k f_\Omega(g; \alpha + k, 2\beta), \quad a_k = (2k)^{k-1}\sum_{l=0}^{k-1} b_{k-l} a_l, \quad b_k = k\beta \sum_{i=1}^{Nn} \eta_i \lambda_i^{c_i} + \sum_{i=1}^{Nn} c_i^k.$$
- **Discrepancies**: Relative to Ruben (1962) and Proposition 3.3, three formulas in lines `246-266` are incorrect:
  1. Line `262` prints $k \beta \sum_{i=1}^{Nn} \eta_i \lambda_i^{c_i} + \sum_{i=1}^{Nn} c_i^k$ instead of Ruben's $b_k = k \beta \sum_{i=1}^{Nn} \frac{\eta_i^2}{\lambda_i} c_i^{k-1} + \sum_{i=1}^{Nn} c_i^k$ (also line `258` writes $e^{-\eta/2}$ with $\eta = \sum_i \eta_i^2$, i.e., $e^{-\frac{1}{2}\sum_i \eta_i^2}$).
  2. Line `259` writes a prefactor $(2k)^{k-1}$ in $a_k$ instead of $\frac{1}{2k}$, causing the gamma-mixture series to diverge for every $g > 0$.
  3. Line `246-254` omits the additive constant shift $c_0 = x^\top P x - \eta^\top \Lambda \eta$, so the true density of $G_N^K(x)$ is $g \mapsto f_Q(g - c_0)$ rather than $f_Q(g)$ whenever $c_0 \ne 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_2510_23332.corollary31_bk_formula_disproof` exhibits valid parameters ($\beta = 1/2$, $\lambda = [1]$, $\eta = [1]$) where literal $b_2 = 5/4 \ne 3/4$.
  - `Papers.arxiv_2510_23332.corollary31_ak_divergent_disproof` exhibits valid parameters ($\beta = 1/2$, $\lambda = [1]$, $\eta = [0]$, $g = 1$) where the $(2k)^{k-1}$ gamma series is non-summable.
  - `Papers.arxiv_2510_23332.corollary31_unshifted_density_disproof` exhibits a complete 1-dimensional LQR system ($A = B = K = 0$, $Q = R = P = \Sigma = 1$, $\gamma = 1/2$, $x = [1]$, $N = 1$, $\beta = 1/4$) where $c_0 = 1$, giving $\mathbb{P}(G_1^K(x) \in (0, 1)) = 0$ while the unshifted Ruben density assigns strictly positive measure to $(0, 1)$.
- **Formalization**: `PaperLib.Probability.Distributions.RubenSeries` and `PaperLib.Probability.Distributions.RubenQuadraticForm` formalize Ruben's convergent recurrence (`ProbabilityTheory.rubenB`, `ProbabilityTheory.rubenA`, `ProbabilityTheory.rubenPDF`), and `Papers.arxiv_2510_23332.{exists_rubenBeta_valid, hasLaw_truncatedReturn_rubenPDF, hasPDF_truncatedReturn_rubenPDF, pdf_eq_rubenPDF_truncatedReturn}` prove the exact shifted gamma-mixture law and Lebesgue PDF $g \mapsto \mathrm{rubenPDF}(\beta, \lambda, \eta, g - c_0)$ of $G_N^K(x)$.

## Source & Attribution

- **Title**: *Quadratic Truncated Random Return in Distributional LQR: Positive Definiteness, Density, and Log-Concavity*
- **Author(s)**: Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao
- **Copyright**: Copyright © 2025 Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23332 (`arXiv:2510.23332`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Axiom foundation**: Every declaration in `Papers.arxiv_2510_23332` and all supporting `PaperLib` modules is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.
- **Compiled scope & repairs**: All mathematical definitions, propositions, lemmas, theorems, corollaries, and analytical example claims in `arXiv:2510.23332v1` are formalized inside `namespace Papers.arxiv_2510_23332`. Three repairable mathematical discrepancies identified in the source text are accompanied by standard-Lean-axiom counterexample theorems and sharp amended theorems documented in [Formalization Notes](#formalization-notes):
  1. The lower eigenvalue bound in Theorem 3.1(ii) (`Sec/main-results.tex:71`), repaired by replacing $\|P\|$ with $\lambda_{\min}(P)$ (`Papers.arxiv_2510_23332.le_eigenvalues_blockH`).
  2. Intermediate algebraic steps in the proof of Proposition 3.3 (`Sec/main-results.tex:208,216,239`), repaired via direct orthogonal whitening (`Papers.arxiv_2510_23332.hasLaw_truncatedReturn_eq_const_add_sum_sq`).
  3. The literal $b_k$ formula, $(2k)^{k-1}$ recurrence in $a_k$, and missing constant shift $c_0$ in Corollary 3.1 (`Sec/main-results.tex:246-266`), repaired via the convergent shifted Ruben gamma-mixture density (`Papers.arxiv_2510_23332.hasLaw_truncatedReturn_rubenPDF`, `Papers.arxiv_2510_23332.pdf_eq_rubenPDF_truncatedReturn`).
- **Cited background and omitted numerical plots**:
  - Equations (7) and (9) (`Sec/problem.tex:61-83`) cite prior infinite-horizon distributional-LQR results from Wang et al. (2023) as background context prior to defining $G_N^K(x)$.
  - Table I (`Sec/main-results.tex:168-188`) tabulates decimal values for $N \in \{2,3,5,10,15,20,25\}$; `Papers.arxiv_2510_23332.exam1_spectralBoundBar_lt_and_assumptionPhi` proves the underlying inequalities $\bar{\lambda} < 1/4$, $\phi_i < 1$, and $H_N \succ 0$ symbolically for every $N \in \mathbb{N}$.
  - `Sec/gaussianpdf.pdf` (`Sec/main-results.tex:283`) and `Sec/logconcave.pdf` (`Sec/example.tex:9`) are absent from the `arXiv:2510.23332v1` source tarball and depict empirical numerical plots; all analytical claims of Example 3.2 and Example 4 (`exam2_*`, `exam4_*`) are proved in Lean.

## Module Architecture

Supporting reusable theories reside in `PaperLib` and are imported directly:

- `PaperLib.Analysis.Matrix.BlockSpectralGershgorin`: Feingold–Varga spectral block Gershgorin theorem, block strict spectral diagonal dominance, and Ostrowski congruence eigenvalue bounds for `Matrix.ofSigmaBlocks`.
- `PaperLib.Probability.Distributions.RubenSeries`: Ruben (1962) contraction factors, recurrence coefficients $a_k, b_k$, holomorphic generating function, unit normalization, and series regularity.
- `PaperLib.Probability.Distributions.RubenQuadraticForm`: moment-generating-function proof of nonnegativity and the shifted Ruben gamma-mixture law/PDF for positive-definite Gaussian quadratic forms.

Paper-specific formalization modules:

| File | Mathematical content |
|:--- |:--- |
| [`Papers/arxiv_2510_23332.lean`](Papers/arxiv_2510_23332/) | Root export umbrella for `Papers.arxiv_2510_23332` |
| [`Defs.lean`](Papers/arxiv_2510_23332/Defs.lean) | LQR closed-loop system, Lyapunov equation, $G_N^K(x)$, $H_N$, $L_N$, $c$, $\hat{A}_K$, $\bar{\lambda}$, $\phi_i$, `AssumptionPhi` |
| [`QuadraticAndPosDef.lean`](Papers/arxiv_2510_23332/QuadraticAndPosDef.lean) | `Prop:quadratic`, `Lem:AhatK`, `The:posdef`, $\|P\|$ lower-bound counterexample, and $\lambda_{\min}(P)$ repair |
| [`PosDefScalarAndExample1.lean`](Papers/arxiv_2510_23332/PosDefScalarAndExample1.lean) | Unconditional trajectory-cost positivity of $H_N$, scalar Proposition 3.2, and Example 3.1 |
| [`GaussianDensity.lean`](Papers/arxiv_2510_23332/GaussianDensity.lean) | Gaussian stacking, Proposition 3.3 (`The:density`), amended Corollary 3.1, proof/corollary formalization notes counterexamples, and Example 3.2 |
| [`LogConcaveCdf.lean`](Papers/arxiv_2510_23332/LogConcaveCdf.lean) | Sublevel-set geometry (`Coro:convexlevelset`), CDF log-concavity (`The:logconcave`), and Example 4 (vehicle steering) |

## Paper-to-Lean Correspondence

| Paper Reference | Compiled Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Feingold–Varga Block Gershgorin (`Lemma:blockdomi`) | `Sec/problem.tex:9-14` | `Matrix.exists_mem_blockSpectralGershgorinSet_of_hasEigenvalue`, `Matrix.IsHermitian.exists_blockSpectralLowerBound_le_eigenvalues_real` (`BlockSpectralGershgorin`) |
| Block Diagonal Dominance (`Def:blockdominant`) | `Sec/problem.tex:18-23` | `Matrix.IsBlockSpectralDiagDominant`, `Matrix.IsBlockStrictSpectralDiagDominant`, `posDef_ofSigmaBlocks_of_posDef_diag` |
| Discounted LQR & Lyapunov Eq. (`Eq:Lyapunov`) | `Sec/problem.tex:32-47` | `closedLoopMat`, `closedLoopCost`, `IsLyapunovSol`, `IsLyapunovSol.posDef`, `IsLyapunovSol.eq_of_isLyapunovSol` |
| Truncated Random Return $G_N^K(x)$ (`eq:approxreturn`) | `Sec/problem.tex:71-77` | `truncatedReturn` |
| Quadratic Form $S(Z)$, $H_N$, $L_N$, $c$ (`Prop:quadratic`) | `Sec/main-results.tex:4-24` | `blockH`, `linearCoeff`, `constCoeff`, `quadReturnForm`, `stackVec`, `truncatedReturn_eq_quadReturnForm`, `map_truncatedReturn_eq_map_quadReturnForm` |
| Scaled Closed-Loop Matrix $\hat{A}_K$ (`Lem:AhatK`) | `Sec/main-results.tex:32-54` | `scaledClosedLoopMat`, `scaledClosedLoopMat_transpose_mul_self`, `spectralBoundBar`, `l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar` |
| Dominance Condition $\phi_i < 1$ (`Ass:phi`) | `Sec/main-results.tex:57-63` | `phiTerm`, `AssumptionPhi` |
| Positive Definiteness & Upper Bound (`The:posdef`) | `Sec/main-results.tex:65-120` | `blockH_eq_blockDiag_cfcSqrt_congruence`, `isBlockStrictSpectralDiagDominant_scaledBlockH`, `blockH_posDef_of_assumptionPhi`, `eigenvalues_blockH_le` |
| Lower Eigenvalue Bound (`The:posdef` (ii)) | `Sec/main-results.tex:71` | Refuted literally by `the_posdef_lower_bound_disproof`; adjusted formulation `le_eigenvalues_blockH` (see `## Formalization Notes`) |
| Scalar Systems $n = 1$ (Proposition 3.2) | `Sec/main-results.tex:123-131` | `scalarBlockH`, `scalarBlockH_det`, `scalarBlockH_leadingPrincipalMinor_pos`, `blockH_posDef_fin_one`, plus general `blockH_posDef_of_isLyapunovSol` |
| Data Center Cooling (`Exam:exam1`) | `Sec/main-results.tex:138-188` | `exam1A`..`exam1Gamma`, `exam1P`, `exam1_closedLoopMat_l2_opNorm_le`, `exam1_isLyapunovSol`, `exam1P_posDef`, `exam1_spectralBoundBar_lt_and_assumptionPhi` |
| Gaussian Noise & Noncentral $\chi^2$ Law (`The:density`) | `Sec/main-results.tex:193-240` | `sigmaBlockDiag`, `gammaQuadMat`, `densityEigenvalues`, `gaussianQuadCoord`, `gaussianQuadShift`, `gaussianQuadConstShift`, `quadReturnForm_eq_gaussianQuadConstShift_add_sum_sq`, `quadReturnForm_eq_paper_eq197_of_d_zero`, `hasLaw_truncatedReturn_eq_const_add_sum_sq`; formalization notes witnessed by `the_density_proof_formula_disproof` |
| Explicit Ruben PDF (Corollary 3.1) | `Sec/main-results.tex:243-268` | Amended theorems `exists_rubenBeta_valid`, `hasLaw_truncatedReturn_rubenPDF`, `hasPDF_truncatedReturn_rubenPDF`, `pdf_eq_rubenPDF_truncatedReturn`; literal-formula disproofs `corollary31_bk_formula_disproof`, `corollary31_ak_divergent_disproof`, `corollary31_unshifted_density_disproof` |
| Gaussian PDF Example (Example 3.2) | `Sec/main-results.tex:269-286` | `exam2Sigma`, `exam2X`, `exam2Sigma_posDef`, `exam2_blockH_posDef`, `exam2_exists_rubenBeta_valid`, `exam2_truncatedReturn_hasPDF`, `exam2_pdf_eq_rubenPDF` |
| Convex Compact Sublevel Sets (`Coro:convexlevelset`) | `Sec/main-results.tex:298-307` | `sublevelSet`, `convexOn_quadReturnForm`, `convex_sublevelSet`, `isClosed_sublevelSet`, `isBounded_sublevelSet`, `isCompact_sublevelSet` |
| Log-Concavity of CDF (`The:logconcave`) | `Sec/main-results.tex:309-375` | `epigraphQuadSet`, `logConcave_ofReal_cdf_truncatedReturn`, `logConcaveOn_cdf_truncatedReturn`, `concaveOn_log_cdf_truncatedReturn`, `logConcave_cdf_truncatedReturn_ofReal`, `logConcave_stackProd`, `logConcave_cdf_truncatedReturn_of_iIndepFun` |
| Vehicle Steering Example (Section 4) | `Sec/example.tex:1-13` | `exam4A`..`exam4X`, `exam4P`, `exam4_closedLoopMat_l2_opNorm_lt_one`, `exam4_isLyapunovSol`, `exam4P_posDef`, `exam4_blockH_posDef`, `exam4_logConcave_cdf`, `exam4_logConcave_cdf_witness` |
