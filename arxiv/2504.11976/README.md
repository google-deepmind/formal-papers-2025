# Stochastic Quadrature Rules for Solving PDEs using Neural Networks (`arXiv:2504.11976v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jamie M. Taylor and David Pardo, *Stochastic Quadrature Rules for Solving
PDEs using Neural Networks* (`arXiv:2504.11976v3`,
`StochasticIntegrationFinal.tex`).

## Scope & Verification Summary

All definitions, constructions, propositions, remarks, algorithms, and theoretical derivations in
`StochasticIntegrationFinal.tex` are formalized inside
`namespace Papers.arxiv_2504_11976` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms.

- **Empirical plots and tables**: Sections 3, 5, 6.3, and 7 include numerical experiments, box plots, and
  empirical variance tables (Tables 1–2 and Figures 1, 3, 6–11); these experimental training runs
  are not formal mathematical theorems. All mathematical constructions and theoretical claims in
  those sections—including the $2m^2$ triangular and $5m^3$ five-tetrahedra Kuhn/Coxeter partitions
  of $[0, 1]^d$, the Section 7.3 $m = 3$ mesh count ($135$ tetrahedra and $1{,}755$ quadrature
  points), the asymptotic error and variance rates, and the stochastic-gradient covariance trace
  identities—are formally proved.
- **Pointwise evaluation on a null hyperplane for 3D $P_3$**: In 3D, the tensor-product
  Siegel–O'Brien rule $P_3^{\mathrm{3D}}$ evaluates on the Lebesgue-null hyperplane $\{x_0 = 0\}$.
  Unbiasedness is therefore proved for every `ContinuousOn` integrand on $[-1, 1]^3$
  (`Papers.arxiv_2504_11976.isUnbiased_p3Measure3D_of_continuousOn`), while
  `Papers.arxiv_2504_11976.not_isUnbiasedRule_p3Measure3D` records that the full $L^1$-representative
  unbiasedness predicate fails on functions modified on $\{x_0 = 0\}$.
- **Sharp variance rate for $P_2^{\mathrm{tet}}$**: For $p = 2, d = 3$, Proposition B.3 gives the
  sharp variance rate $O(N^{-1 - (2p+2)/d}) = O(N^{-3})$
  (`Papers.arxiv_2504_11976.p2Tet_mesh_error_and_variance`), which directly implies the printed
  $O(N^{-8/3})$ bound (`Papers.arxiv_2504_11976.p2Tet_mesh_variance_neg_eight_thirds`) for all
  $N \ge 1$.
- **Source discrepancies**: Seven minor mathematical discrepancies in the compiled `v3` preprint
  are documented in [Formalization Notes](#formalization-notes), each paired with a formal
  counterexample or discrepancy witness proved under standard Lean axioms and a repaired theorem
  used downstream.

## Module Overview

Entry point: `Papers/arxiv_2504_11976.lean` (`Papers.arxiv_2504_11976`).

Reusable quadrature foundations live in `PaperLib.NumericalAnalysis.Quadrature.MonteCarlo` and
`PaperLib.NumericalAnalysis.Quadrature.StochasticMesh`. The paper-specific formalization is
organized into 14 modules under `Papers/arxiv_2504_11976/`:

1. **`DeepRitz.lean`** (Sections 2, 3, 4.3): Open/closed unit hypercubes, manufactured solution
   $u^*$, continuum Deep Ritz energy on `TauCeti.W1p0 volume (unitCubeOpen d) 2`, weak Dirichlet
   Poisson existence/uniqueness, Gateaux first variation matching the VPINN/WAN weak form
   (`hasDerivAt_drmContinuumLoss`, `isWeakPoissonSolution_iff_firstVariation_zero`), exact
   energy-error identity, normalized boundary cutoff, 3-hidden-layer width-30 `tanh` `ANNChain`
   ($1{,}951$, $1{,}981$, $2{,}011$ trainable parameters), discretized DRM loss,
   automatic-differentiation quadrature inheritance, PINN vs. DRM interpolation property contrast,
   catastrophic unboundedness of deterministic DRM quadrature over $C^\infty_c(\Omega)$,
   stochastic-gradient covariance matrix properties, Barakat–Bianchi Adam variant (Algorithm 1),
   hyperparameter schedule, and $O(k^{-1/2})$ $H^1_0$ convergence transfer.
2. **`LiteratureRules.lean`** (Sections 4.1, 4.2, 6.1, Appendix B): Vanilla Monte Carlo, importance
   sampling (including uniform-density recovery of vanilla MC and zero-variance optimality),
   stratified Monte Carlo identities, two-element independent stratified Monte Carlo and Neyman
   optimal allocation $N_1 = N\sigma_1/(\sigma_1+\sigma_2)$ with strict variance reduction over
   equal allocation whenever $\sigma_1 \ne \sigma_2$; Propositions B.1, B.2, and B.3 and Remark 4.1
   (nonlinear pullback); Haber's order-0 ($P_0$) and order-1 ($P_1$) rules with mesh variance
   bounds; 1D 3-point Siegel–O'Brien rule $P_3$; and formal counterexamples for the MC variance
   prefactor, $P_1$ printed weight $1 / 2^{d-1}$, and Proposition B.3 exponent.
3. **`TaylorZero.lean`**: Multivariate Taylor polynomial at zero with remainder estimates and
   uniform $m^d$ cubical mesh geometry on $[-1, 1]^d$ and $[0, 1]^d$.
4. **`SiegelOBrienRules.lean`** (Section 6.1): 1D $P_3$ uniform $C^2$/$C^4$ bounds and $O(N^{-9})$
   mesh variance; 2D 5-point Siegel–O'Brien rule $P_3^{\mathrm{2D}}$, polynomial exactness,
   unbiasedness, negative center weights, $C^2$/$C^4$ master bounds, and $O(N^{-5})$ mesh variance.
5. **`SiegelOBrien3DRules.lean`** (Section 6.1): 3D 15-point tensor-product Siegel–O'Brien rule
   $P_3^{\mathrm{3D}}$, stochastic order 3, `ContinuousOn` unbiasedness, $C^4$ master-element bound
   (constant $128/45$), and $O(N^{-4/3})$ error / $O(N^{-11/3})$ variance on uniform $m^3$ meshes.
6. **`SymmetricQuadrature.lean`** (Section 6.1): Vanishing of odd-function integrals on
   $[-1, 1]^d$ and symmetry-induced exactness for all odd functions under Haber's $P_1$ and the
   1D, 2D, and 3D Siegel–O'Brien $P_3$ rules, together with a non-polynomial odd witness.
7. **`TriangleRules.lean`** (Section 6.2.1): Reference equilateral triangle $T$, $2\pi/3$ rotation
   $R$, exact moments up to order 2, 3-point order-1 rule $P_1^{\mathrm{tri}}$, master $C^2$ bound,
   and Devroye barycentric uniform sampler.
8. **`TriangleP2Rules.lean`** (Sections 6.2.2, 6.3, Appendix A.1): 4-point order-2 rule
   $P_2^{\mathrm{tri}}$, polar rejection sampler with exact acceptance rate $3\sqrt{3}/(8\pi)$ and
   printed-rate discrepancy witness, Proposition A.1 in 2D ($C^3$ master bound), and $2m^2$
   triangular mesh of $(0, 1)^2$ with $O(N^{-3})$ ($P_1^{\mathrm{tri}}$) and $O(N^{-4})$
   ($P_2^{\mathrm{tri}}$) variance bounds.
9. **`TetrahedronRules.lean`** (Section 6.2.3): Reference regular tetrahedron $T$, exact moments up
   to order 2, 4-point order-1 rule $P_1^{\mathrm{tet}}$ (with $\det(R_0) = -1$ witness), Klein
   four-group diagonal rule (with closure witness), and Devroye 3D barycentric uniform sampler.
10. **`TetrahedronP2Rules.lean`** (Section 6.2.4, Appendix A.2): Order-12 proper rotation symmetry
    group $G \subset SO(3)$, 13-point order-2 rule $P_2^{\mathrm{tet}}$, unbiasedness, unbounded
    positive/negative weight witnesses, and spherical rejection sampler on $B_{\sqrt{3}}(0)$
    (acceptance rate $2\sqrt{3}/(27\pi)$ and unscaled-radius discrepancy witness).
11. **`TetrahedronMeshRules.lean`** (Sections 6.2.4, 6.3, 7.3, Appendix A.3): Proposition A.1 in 3D
    ($C^3$ master bound for $P_2^{\mathrm{tet}}$), Kuhn/Coxeter five-tetrahedra partition of
    $[0, 1]^3$, uniform $5m^3$ tetrahedral mesh ($1{,}755$ quadrature points at $m = 3$), and global
    $P_1^{\mathrm{tet}}$ ($O(N^{-7/3})$) and $P_2^{\mathrm{tet}}$ ($O(N^{-3})$ and $O(N^{-8/3})$)
    variance bounds.
12. **`BiasedRuleKernel.lean`** (Section 5): Biased order-1 rule $P_1^b$, exact expectation kernel
    $W_0(x) = 2 + 2|x|\ln(|x|/(1+|x|))$, periodic weight $W_h(x) = W_0(2\operatorname{fract}(x/h)-1)$
    (with printed-formula discrepancy witness), global expectation identity, and deterministic
    $O(N^{-2})$ convergence for fixed $f \in C^2([0, 1])$.
13. **`WeightedDrm.lean`** (Section 5): Expected weighted 1D Deep Ritz energy, Euler–Lagrange
    existence/uniqueness (`biasedDrmSolution`), energy-error minimization equivalence, harmonic mean
    $W_{\mathrm{eff}} \in (2 - 2\ln 2, 1)$ by strict Jensen inequality, and homogenized PDE solution
    $u_0 \ne u^*$ whenever $u^* \ne 0$.
14. **`BiasHomogenization.lean`** (Section 5): Explicit 1D flux representations for $u_h$ and $u_0$,
    uniform and strong $L^2((0, 1))$ convergence $u_h \to u_0$, weak $H^1((0, 1))$ and weak
    $H^1_0((0, 1))$ convergence, exact limiting squared $H^1_0$-seminorm, failure of strong
    $H^1((0, 1))$ / $H^1_0((0, 1))$ convergence and of $L^2$ convergence to $u^*$ whenever
    $u_0 \ne 0$, and the exceptional $f = 0$ a.e. case.

## Source & Attribution

- **Title**: *Stochastic Quadrature Rules for Solving PDEs using Neural Networks*
- **Author(s)**: Jamie M. Taylor, David Pardo
- **Copyright**: Copyright © 2026 Jamie M. Taylor, David Pardo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11976 (`arXiv:2504.11976v3`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records verified mathematical discrepancies encountered during the Lean 4 formalization
of Jamie M. Taylor and David Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural
Networks* (`arXiv:2504.11976v3`, compiled source
`StochasticIntegrationFinal.tex`). Every discrepancy below is
accompanied by a formal counterexample or discrepancy witness proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) together with the corrected statement formalized
downstream.

### 1. Monte Carlo Variance Prefactor (Section 4.1, `StochasticIntegrationFinal.tex:219`)

- **Printed statement**: Equation (5) (`StochasticIntegrationFinal.tex:216-221`) writes
  $$\operatorname{Var}(Q(f;(\mathbf{x}_n)_{n=1}^N)) = \frac{|\Omega|}{N}\left(\frac{1}{|\Omega|}\int_\Omega f(\mathbf{x})^2\,d\mathbf{x} - \left(\frac{1}{|\Omega|}\int_\Omega f(\mathbf{x})\,d\mathbf{x}\right)^2\right).$$
- **Discrepancy & repair**: Since $Q(f;(\mathbf{x}_n)_{n=1}^N) = \frac{|\Omega|}{N}\sum_{n=1}^N f(\mathbf{x}_n)$, scaling by $|\Omega|$ multiplies the variance by $|\Omega|^2$, giving prefactor $\frac{|\Omega|^2}{N}$ rather than $\frac{|\Omega|}{N}$.
- **Formal witness**: `Papers.arxiv_2504_11976.mc_variance_printed_formula_counterexample` (`LiteratureRules.lean`) evaluates $\Omega = (0, 2) \subset \mathbb{R}$, $N = 1$, $f(x) = x_0$, showing the true Monte Carlo variance is $4/3$ whereas the printed formula gives $2/3$.
- **Repaired theorem**: `Papers.arxiv_2504_11976.mc_variance_corrected` (`LiteratureRules.lean`).

### 2. Periodic Extension Formula for $W_h$ (Section 5, `StochasticIntegrationFinal.tex:516`)

- **Printed statement**: `StochasticIntegrationFinal.tex:516` describes $W_h(x)$ as the $h$-periodic extension of $W_0\left(\frac{1}{2h}(x+1)\right)$.
- **Discrepancy & repair**: Under the affine map from master element $[-1, 1]$ to the subinterval $[nh, (n+1)h]$ ($h = 1/N$), the inverse coordinate is $z = 2(x/h - \lfloor x/h \rfloor) - 1 = 2\operatorname{fract}(x/h) - 1 \in [-1, 1)$, so $W_h(x) = W_0(2\operatorname{fract}(x/h) - 1)$ (matching `Wplot.pdf`). By contrast, $W_0\left(\frac{1}{2h}(x+1)\right)$ at $h = 1/4$ and $x = 0$ evaluates to $W_0(2) < W_0(1) = W_{1/4}(0)$, outside the master domain $[-1, 1]$.
- **Formal witness**: `Papers.arxiv_2504_11976.printedPeriodicBiasFormula_ne_periodicBiasKernel` (`BiasedRuleKernel.lean`).
- **Repaired construction & theorem**: `Papers.arxiv_2504_11976.periodicBiasKernel` and `Papers.arxiv_2504_11976.integral_meshEval_p1BiasedMeasure` (`BiasedRuleKernel.lean`).

### 3. Weights of Haber's $P_1$ Antipodal Rule on $[-1, 1]^d$ (Section 6.1, `StochasticIntegrationFinal.tex:562-566`)

- **Printed statement**: `StochasticIntegrationFinal.tex:562-566` defines the two-point order-1 rule $P_1$ on $\Omega_0 = [-1, 1]^d$ with weights $w_1 = w_2 = \frac{1}{2^{d-1}}$ and
  $$Q_M(f;\xi) = \frac{1}{2^{d-1}}\bigl(f(\mathbf{x}_1) + f(-\mathbf{x}_1)\bigr),$$
  stating that this rule is exact for all linear functions and unbiased.
- **Discrepancy & repair**: Since $|[-1, 1]^d| = 2^d$, the two equal weights must satisfy $w_1 + w_2 = 2^d$, i.e., $w_1 = w_2 = 2^{d-1}$ rather than $\frac{1}{2^{d-1}}$. For every $d \ge 2$ and $f \equiv 1$, the printed formula evaluates to $2^{2-d} \ne 2^d$ (e.g., $1 \ne 4$ at $d = 2$), failing both constant/order-1 exactness and unbiasedness. Using $w_1 = w_2 = 2^{d-1}$ restores order-1 exactness, unbiasedness, and the $O(N^{-1-4/d})$ mesh variance bound.
- **Formal witness**: `Papers.arxiv_2504_11976.p1Antipodal_printed_weight_counterexample` (`LiteratureRules.lean`).
- **Repaired construction & theorems**: `Quadrature.antipodalCubeRule`, `Quadrature.isExactOrder_antipodalCubeRule_one`, `Quadrature.isUnbiasedRule_map_antipodalCubeRule` (`PaperLib/NumericalAnalysis/Quadrature/StochasticMesh.lean`), and `Papers.arxiv_2504_11976.p1Antipodal_mesh_error_and_variance` (`LiteratureRules.lean`).

### 4. Acceptance Rate of the 2D $P_2^{\mathrm{tri}}$ Polar Rejection Sampler (Section 6.2.2, `StochasticIntegrationFinal.tex:643`)

- **Printed statement**: `StochasticIntegrationFinal.tex:643` states that rejecting samples from $\frac{2}{\pi}|\mathbf{x}|^2$ on the unit disk $B_1(0)$ outside the reference triangle $T$ has acceptance rate $\frac{3\sqrt{3}}{4\pi} \approx 41\%$.
- **Discrepancy & repair**: Since $\int_T |\mathbf{x}|^2\,d\mathbf{x} = \frac{3\sqrt{3}}{16}$ and $\int_{B_1(0)} |\mathbf{x}|^2\,d\mathbf{x} = \frac{\pi}{2}$, the weighted acceptance probability is
  $$\frac{\int_T |\mathbf{x}|^2\,d\mathbf{x}}{\int_{B_1(0)} |\mathbf{x}|^2\,d\mathbf{x}} = \frac{3\sqrt{3}/16}{\pi/2} = \frac{3\sqrt{3}}{8\pi} \approx 20.7\%,$$
  half the printed ratio (which omits the factor $1/2$ from $\int_0^1 r^3\,dr = 1/4$).
- **Formal witness**: `Papers.arxiv_2504_11976.triRejectionAcceptanceProb_ne_printed` (`TriangleP2Rules.lean`).
- **Repaired theorems**: `Papers.arxiv_2504_11976.triRejectionAcceptanceProb_eq` and `Papers.arxiv_2504_11976.cond_map_triDiskSample_refTriangle` (`TriangleP2Rules.lean`).

### 5. Symmetry Matrix $R_0$ and Diagonal Matrices for $P_1^{\mathrm{tet}}$ (Section 6.2.3, `StochasticIntegrationFinal.tex:660-665, 690-693`)

- **Printed statements**:
  1. `StochasticIntegrationFinal.tex:660-665` refers to $R_0 = \begin{pmatrix}0&0&-1\\0&-1&0\\1&0&0\end{pmatrix}$ as a "rotation matrix".
  2. `StochasticIntegrationFinal.tex:690-693` state that the four diagonal matrices $R_1 = \operatorname{diag}(1,1,1)$, $R_2 = \operatorname{diag}(1,-1,-1)$, $R_3 = \operatorname{diag}(-1,-1,1)$, $R_4 = \operatorname{diag}(-1,1,-1)$ "are not closed under multiplication".
- **Discrepancy & repair**:
  1. $R_0$ is an improper orthogonal symmetry (rotary reflection) of $T$ with $\det(R_0) = -1 \ne 1$, so $R_0 \in O(3) \setminus SO(3)$; all quadrature properties ($R_0 T = T$, $R_0^4 = I$, $I + R_0 + R_0^2 + R_0^3 = 0$, measure preservation) remain completely valid.
  2. $\{R_1, R_2, R_3, R_4\}$ is closed under matrix multiplication and forms the Klein four-group $V_4 \subset SO(3)$ (each non-identity element has order $2$ and the product of any two distinct non-identity elements is the third).
- **Formal witnesses**: `Papers.arxiv_2504_11976.det_tetR0Matrix_ne_one` and `Papers.arxiv_2504_11976.kleinDiagMatrices_mul_closed` (`TetrahedronRules.lean`).
- **Verified downstream results**: `Papers.arxiv_2504_11976.isExactOrder_p1TetRule_one`, `Papers.arxiv_2504_11976.isUnbiasedRule_map_p1TetRule`, and `Papers.arxiv_2504_11976.isUnbiasedRule_map_kleinTetRule` (`TetrahedronRules.lean`).

### 6. Proposal Radius for the 3D $P_2^{\mathrm{tet}}$ Spherical Rejection Sampler (Section 6.2.4, `StochasticIntegrationFinal.tex:734`)

- **Printed statement**: `StochasticIntegrationFinal.tex:734` writes the radial sampling formula as $r = \sqrt[5]{u}$ with $u \sim \mathcal{U}(0, 1)$, while `StochasticIntegrationFinal.tex:736-738` computes the acceptance probability over $B_{\sqrt{3}}(0)$.
- **Discrepancy & repair**: The reference tetrahedron $T$ has vertices $(\pm 1, \pm 1, \pm 1)$ at Euclidean radius $\sqrt{3}$, so $T \not\subset B_1(0)$. Sampling $r = \sqrt[5]{u}$ restricts proposals to the unit ball $B_1(0)$ and assigns probability $0$ to the nonempty region $B((1,1,1), 1/4) \cap T$. Scaling the radius to $r = \sqrt{3}\sqrt[5]{u}$ samples from $B_{\sqrt{3}}(0) \supset T$ with density proportional to $|\mathbf{x}|^2$ and exact acceptance probability $\frac{2\sqrt{3}}{27\pi}$.
- **Formal witness**: `Papers.arxiv_2504_11976.unscaledTetBallSample_misses_vertex_ball` (`TetrahedronP2Rules.lean`).
- **Repaired construction & theorem**: `Papers.arxiv_2504_11976.tetBallSample` and `Papers.arxiv_2504_11976.cond_map_tetBallSample_refTetrahedron` (`TetrahedronP2Rules.lean`).

### 7. Sign of Exponent in Proposition B.3 Mesh-Count Hypothesis (Appendix B, `StochasticIntegrationFinal.tex:1384`)

- **Printed statement**: Proposition B.3 (`StochasticIntegrationFinal.tex:1384`) assumes $h^d \lesssim N = J N_e \lesssim h^d$ alongside $\operatorname{diam}(E_n) \lesssim h$ and $|E_n| \lesssim h^d$.
- **Discrepancy & repair**: Since $N_e$ elements of volume $\sim h^d$ partition a fixed domain $\Omega$, the mesh count scales as $N = J N_e \sim h^{-d}$ (negative exponent), not $h^d$. Under the literal printed hypothesis $h^d \lesssim N \lesssim h^d$, taking $h = N_e$ in 1D satisfies $\operatorname{diam}(E_n) \le 1 \le h$ and $|E_n| \le 1 \le h$ for a coarse/degenerate partition whose quadrature variance stays bounded below by $1/192$ as $N_e \to \infty$, refuting any $O(N^{-3})$ decay. Replacing $h^d$ by $h^{-d}$ (equivalently $h \sim N^{-1/d}$) recovers both the uniform error bound $O(N^{-(p+1)/d})$ and variance bound $O(N^{-1-(2p+2)/d})$.
- **Formal witness**: `Papers.arxiv_2504_11976.prop_appendixB3_positive_exponent_counterexample` (`LiteratureRules.lean`).
- **Repaired theorems**: `Papers.arxiv_2504_11976.prop_appendixB3_uniform_error_bound` and `Papers.arxiv_2504_11976.prop_appendixB3_variance_bound` (`LiteratureRules.lean`).
