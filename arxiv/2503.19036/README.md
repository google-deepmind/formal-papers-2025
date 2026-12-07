# Formalization of *Observations on Recurrent Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion Equation*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical discrepancies and formalization notes found while
translating the compiled source (`arXiv:2503.19036v2`) into
Lean 4. All theorem statements, counterexamples, and amended results cited below compile under standard
Lean axioms inside `namespace Papers.arxiv_2503_19036`.

---

### 1. Section 2.2 (Eq. (8)): DFT eigenvector scaling and odd-$N$ index range

- **Source statement**: Section 2.2 defines the unit-norm DFT eigenvectors
  $[\mathbf{v}_{\eta + (N+1)\psi}]_{k+1} = \frac{1}{\sqrt{N+1}} e^{2\pi i \eta k / (N+1)}$, and
  Eq. (8) (together with the preceding display for $\mathbf{u}(0)$) expresses the sampled initial
  data and solution as
  $\mathbf{u}(0) = \sum_{\eta=-\lfloor N/2\rfloor}^{\lfloor N/2\rfloor} \mathbf{v}_\eta \sum_{\psi\in\mathbb{Z}} b_{\eta+(N+1)\psi}(0)$
  and $\mathbf{u}(t) = \sum_{\eta=-\lfloor N/2\rfloor}^{\lfloor N/2\rfloor} \mathbf{v}_\eta \beta_\eta(t)$.
- **Discrepancies**:
  1. **Missing normalization factor $\sqrt{N+1}$**: Because $\mathbf{v}_\eta$ carries the factor
     $(N+1)^{-1/2}$, expanding $u(x_k, t)$ in the basis $\{\mathbf{v}_\eta\}$ requires multiplying
     each vector $\mathbf{v}_\eta$ by $\sqrt{N+1}$.
  2. **Odd-$N$ summation bounds**: The symmetric range $\eta \in \{-\lfloor N/2\rfloor, \dots, \lfloor N/2\rfloor\}$
     has cardinality $2\lfloor N/2\rfloor + 1$, which covers all $N + 1$ congruence classes modulo
     $N + 1$ only when $N$ is even; when $N$ is odd, it has only $N$ indices and omits one mode
     modulo $N + 1$ (e.g., $\eta = 1$ when $N = 1$).
- **Lean witnesses** (`SpatialCollocation/PeriodicCollocation.lean`):
  - `sampledInitial_missing_sqrt_witness` proves at $N = 2$ with $b_0(0) = 1$ (and $b_\eta(0) = 0$
    otherwise) that the exact sample satisfies $u_0(0) = 1$ while the unscaled sum evaluates to
    $1/\sqrt{3} \neq 1$.
  - `sampledInitial_odd_N_omission_witness` proves at $N = 1$ with $b_1(0) = 1$ that the exact
    sampled initial data equals $(1, -1)$ while the symmetric range $-\lfloor 1/2\rfloor \le \eta \le \lfloor 1/2\rfloor$
    yields $(0, 0)$.
- **Repaired formalization** (`PeriodicCollocation.lean`): `sampledExactSolution_eq_sum_dftModeVec`
  establishes the identity for every $N \in \mathbb{N}$ using the canonical $N+1$-element index set
  `centeredFreqRep N r = r - ⌊N/2⌋` ($0 \le r \le N$) and explicit factor $\sqrt{N+1}$, while
  `sampledExactSolution_eq_sum_Icc_of_even` recovers the symmetric interval form when `Even N`.

---

### 2. Section 2.3 (Eq. (12)): Lagrange product indexing in Adams–Bashforth weights

- **Source statement**: Eq. (12) writes
  $$\alpha_l = \int_0^1 \prod_{\substack{j = 0 \\ j \neq (s - l)}}^{s - 1} \frac{\tau + s - (j + 1)}{s - l - j}\,d\tau.$$
- **Note**: For $0$-based indices $j, l \in \{0, \dots, s - 1\}$ matching the integration
  nodes $t - j h_t$, the Lagrange basis polynomial for index $l$ omits $j = s - 1 - l$ (using the
  shifted variable $j' = s - 1 - j$ or exclusion $j \neq s - 1 - l$ and denominator $s - 1 - l - j$).
  Writing $j \neq s - l$ and $s - l - j$ leaves all $s$ factors in the $l = 0$ product ($s \notin \{0, \dots, s - 1\}$)
  and mis-indexes the remaining weights.
- **Lean witness** (`MultistepStability/AdamsBashforth.lean`):
  `paperLiteralABWeight_two_fails_const` proves for $s = 2$ that the literal printed formula
  evaluates to $5/12$ at $l = 0$ and $3/2$ at $l = 1$, summing to $23/12 \neq 1$.
- **Repaired formalization** (`AdamsBashforth.lean`): `adamsBashforthWeight` uses the corrected
  index exclusion `j ≠ s - 1 - l` and denominator `s - 1 - l - j`, and
  `adamsBashforthWeight_eq_integral_lagrangeBasis`, `sum_adamsBashforthWeight_eq_one`, and
  `adamsBashforth_quadrature_exact` verify exactness on all polynomials of degree $< s$.

---

### 3. Section 2.4 (Linear Stability): Root count of the companion characteristic polynomial

- **Source statement**: Section 2.4 refers to the roots of the degree-$s$ characteristic polynomial
  $p(\zeta)$ of the $s \times s$ companion matrix $M$ as $\zeta_0, \zeta_1, \dots, \zeta_s$ ($s + 1$
  indexed symbols).
- **Note**: Since $M$ has dimension $s \times s$, its characteristic polynomial has degree $s$
  and therefore $s$ complex roots counted with multiplicity, rather than $s + 1$.
- **Lean witness** (`MultistepStability/LinearStability.lean`):
  `charpoly_multistepAmpMatrix_natDegree_and_card_roots` proves for every $s$, $\alpha$, and $\xi$
  that `(multistepAmpMatrix s α ξ).charpoly.natDegree = s` and
  `(multistepAmpMatrix s α ξ).charpoly.roots.card = s < s + 1`.

---

### 4. Section 2.4 (Linear Stability): Nilpotent norm in the Jordan form of $M$

- **Source statement**: Section 2.4 writes $M = W(Z + P)W^{-1}$ for the Jordan form of $M$ and states
  that "$P$ is a nilpotent matrix with $\|P\| = 1$."
- **Note**: When $M$ is diagonalizable (including the $0$-step limit $\xi = 0$ of AB-2, where
  $M_{\mathrm{AB2}}(0) = \bigl(\begin{smallmatrix} 1 & 0 \\ 1 & 0 \end{smallmatrix}\bigr)$ has distinct
  eigenvalues $1$ and $0$), the nilpotent component $P$ vanishes identically and has norm $\|P\| = 0$.
  In general, the Jordan normal form satisfies the dichotomy $P = 0 \lor \|P\| = 1$.
- **Lean witnesses** (`MultistepStability/LinearStability.lean`):
  - `exists_jordan_decomposition_diagonalizable_witness` constructs an explicit similarity
    decomposition of $M_{\mathrm{AB2}}(0)$ with $P = 0$ and $\|P\| = 0$.
  - `forall_jordan_decomposition_ab2_zero_eq_zero` proves that **every** similarity decomposition
    $M_{\mathrm{AB2}}(0) = W(Z + P)W^{-1}$ with $Z$ diagonal, $P$ nilpotent, and $ZP = PZ$ forces
    $P = 0$ and $\|P\| = 0$.
- **Repaired formalization** (`LinearStability.lean`): `exists_jordan_decomposition_multistepAmpMatrix`
  establishes the exact dichotomy `P = 0 ∨ ‖P‖ = 1` for all $s \ge 1$ and $\xi \in \mathbb{C}$,
  supporting `mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition`.

---

### 5. Section 2.4 (Linear Stability): Sign of the denominator exponent in the boundary locus curve

- **Source statement**: Section 2.4 writes
  $$z h = \frac{e^{i s \theta} - e^{i(s-1)\theta}}{\sum_{l=0}^{s-1} \alpha_l e^{-i(s - 1 - l)\theta}}.$$
- **Note**: Substituting $\zeta = e^{i\theta}$ into the characteristic equation
  $\zeta^s - \zeta^{s-1} - \xi \sum_{l=0}^{s-1} \alpha_l \zeta^{s - 1 - l} = 0$ yields positive
  exponents $+i(s - 1 - l)\theta$ in the denominator rather than $-i(s - 1 - l)\theta$.
- **Lean witness** (`MultistepStability/AB23Stability.lean`):
  `paperLiteralBoundaryCurve_ab2_counterexample` proves that for AB-2 ($s = 2$) at $\theta = \pi/2$,
  the literal printed expression evaluates to $\frac{4}{5} - \frac{2}{5}i$ (which has positive real
  part, does not satisfy $\chi_{M(\xi)}(e^{i\pi/2}) = 0$, and lies outside the AB-2 stability region).
- **Repaired formalization** (`LinearStability.lean`): `stabilityBoundaryCurve` uses the corrected
  $+i(s - 1 - l)\theta$ exponents, and `eval_charpoly_exp_I_mul_eq_zero_iff` proves that $\zeta = e^{i\theta}$
  is a characteristic root if and only if $\xi = \mathrm{stabilityBoundaryCurve}\,s\,\alpha\,\theta$
  whenever the denominator is nonzero.

---

### 6. Section 3 (Network Representation): Assignment matrix $U$ indexing and periodic wrap-around

- **Source statement**: Section 3 defines the $n(N+1) \times (N+1)$ assignment matrix $U$ by setting
  $[U]_{ij} = 1$ if $x_j \in \mathcal{N}_{k,n}$ and $n(k-1) + 1 \le i \le n k$, and $0$ otherwise.
- **Discrepancies**:
  1. The printed condition tests only set membership $x_j \in \mathcal{N}_{k,n}$ rather than
     matching the $r$-th ordered neighbor $x_{k,r}$ for $i = n(k-1) + r$, which makes all $n$ rows
     within block $k$ identical and sums the local stencil values.
  2. Testing only $x_j \in \mathcal{N}_{k,n}$ misses periodic wrap-around neighbors
     $x_j \pm P \in \mathcal{N}_{k,n}$ from the extended sets $\mathcal{S}^+ \cup \mathcal{S}^-$.
- **Lean witness** (`NetworkBackprop/Architecture.lean`):
  `paperLiteralAssignMatrix_counterexample` proves for $P = 1$, $N = 2$, $n = 3$ that (a) all three
  rows of block $k = 1$ in `paperLiteralAssignMatrix` are identical (summing `zI 0 + zI 1 + zI 2`
  instead of routing `(zI 0, zI 1, zI 2)`), and (b) row $0$ of block $k = 0$ assigns column $j = 2$
  entry `0` instead of `1`, missing the periodic wrap-around node $-1/3 \in \mathcal{S}^-$.
- **Repaired formalization** (`Architecture.lean`): `assignMatrix` routes column
  `periodicStencilCol N m k r` into row `(k, r)` (`assignIdx N (2 * m + 1) k r`), under which
  `zetaAdd_eq_multistepVectorSeqReal` proves exact equivalence of the five-layer network with the
  semidiscrete multistep scheme.

---

### 7. Section 4 (Recurrent Loss and Backpropagation): Missing transpose on $Z_\tau^R$ in the backpropagation gradient

- **Source statement**: Section 4 displays
  $$\nabla_{\boldsymbol{\omega}} J(\boldsymbol{\omega}) = \begin{bmatrix} -\frac{c}{h_x} I \\ \frac{\nu}{h_x^2} I \end{bmatrix} \sum_{\tau=1}^T \sum_{q=0}^{Q-1} \sum_{l=0}^{s-1+q} Z_\tau^R(lh_t; \boldsymbol{\omega})\,\boldsymbol{\delta}_{\tau q}^C(lh_t; \boldsymbol{\omega}).$$
- **Note**: Since $Z_\tau^R(lh_t; \boldsymbol{\omega})$ has dimensions $(N + 1) \times n$ and
  $\boldsymbol{\delta}_{\tau q}^C(lh_t; \boldsymbol{\omega})$ has length $N + 1$, the untransposed
  matrix-vector product $Z_\tau^R \boldsymbol{\delta}_{\tau q}^C$ is dimensionally undefined whenever
  $N + 1 \neq n$ (including every parameter setting in the paper, where $n \ll N$). By the chain rule
  applied to $\boldsymbol{\zeta}_\tau^C = Z_\tau^R \mathbf{w}$, the factor must be transposed as
  $(Z_\tau^R(lh_t; \boldsymbol{\omega}))^{\mathsf{T}}\,\boldsymbol{\delta}_{\tau q}^C(lh_t; \boldsymbol{\omega}) \in \mathbb{R}^n$.
  Even when $N + 1 = n$, the untransposed product disagrees with the gradient on a general
  non-symmetric reshape matrix (though on centered periodic grids with $N + 1 = 2m + 1$ the reshape
  matrix happens to be symmetric).
- **Lean witnesses** (`NetworkBackprop/BackpropOptimization.lean`):
  - `paperLiteralConvLayerGrad_ne_true_grad` constructs a non-symmetric $3 \times 3$ reshape matrix
    $Z$ ($N = 2, n = 3$) for which `paperLiteralConvLayerGrad` evaluates coordinate `1` to `0` while
    the verified Fréchet gradient of `reshapeConvStepLoss` has coordinate `1` equal to `-3`.
  - `zetaReshapeAt_transpose_of_eq` and `paperLiteralSquareBackpropStepGrad_eq_backpropStepGrad` show
    why the omission leaves no discrepancy when $N + 1 = 2m + 1$ on centered periodic grids.
- **Repaired formalization** (`BackpropOptimization.lean`): `backpropStepGrad` and `backpropGrad`
  use `(zetaReshapeAt ...)ᵀ *ᵥ deltaConvAt ...`, and `hasFDerivAt_stepLoss`,
  `hasFDerivAt_recurrentLoss`, and `hasDerivAt_recurrentLoss_coord` prove the exact Fréchet and
  partial derivative identities.

---

### 8. Section 5 (Numerical Experiments): Second-derivative stencil sign and zero-mode real part of $D'$

- **Source statement 1**: Section 5 displays the second-order centered-difference stencil weight
  vector as $\mathbf{w}_2' = [\mathbf{0}_{(n-3)/2}^{\mathsf{T}},\, 1,\, 2,\, 1,\, \mathbf{0}_{(n-3)/2}^{\mathsf{T}}]^{\mathsf{T}}$.
- **Discrepancy 1**: The center entry for approximating $\partial_x^2$ must be $-2$ rather than $+2$.
  With $+2$ and $\nu > 0$, the resulting operator maps the constant function $1$ to $4\nu / h_x^2 > 0$
  and places the zero-frequency eigenvalue in the open right half-plane.
- **Lean witnesses** (`SpatialCollocation/CenteredDifference.lean`):
  - `centeredSecondDerivWeightSourceTypo_one_ne` distinguishes the printed vector from
    `lagrangeSecondDerivWeight 1`.
  - `centeredDiffMatrixSourceTypo_mulVec_ones` proves $(D'_{\mathrm{typo}} \mathbf{1})_k = 4\nu / h_x^2 > 0$
    for $P > 0, \nu > 0$.
  - `centeredDiffEigenvalueSourceTypo_zero_pos` proves the zero-mode eigenvalue equals
    $4\nu / h_x^2$ with strictly positive real part.
- **Source statement 2**: Section 5 states that aside from the pure-advection ($\nu = 0, c > 0$)
  and pure-diffusion ($\nu > 0, c = 0$) cases, "the eigenvalues exist on a curve in the left half of
  the complex plane, with negative real part."
- **Discrepancy 2**: On a periodic grid, constant vectors lie in $\ker(D')$, so the zero-frequency
  eigenvalue $\lambda'_0 = 0$ always has real part $0$ rather than strictly negative real part; strict
  negativity $\mathrm{Re}(\lambda'_\eta) < 0$ holds for all non-constant modes
  $\eta \not\equiv 0 \pmod{N + 1}$ when $\nu > 0$.
- **Lean witnesses & repaired formalization** (`CenteredDifference.lean`):
  `centeredDiffEigenvalue_zero_mod` proves $\lambda'_\eta = 0$ when $\eta \equiv 0 \pmod{N + 1}$, and
  `centeredDiffEigenvalue_re_neg_iff` proves $(\lambda'_\eta).\mathrm{re} < 0 \iff (\eta : \mathrm{ZMod}\,(N+1)) \neq 0$
  for $P > 0$ and $\nu > 0$.

## Source & Attribution

- **Title**: *Observations on Recurrent Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion Equation*
- **Author(s)**: Jonah A. Reeger
- **Copyright**: Copyright © 2025 Jonah A. Reeger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19036v2 (`arXiv:2503.19036v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

All formalized definitions, lemmas, and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_19036`, re-exported from [Papers/arxiv_2503_19036.lean](Papers/arxiv_2503_19036/).

- **Formalized mathematical scope (Sections 2–6)**: Every formalizable mathematical definition and result in `arXiv:2503.19036v2`, covering:
  - the continuous $P$-periodic advection–diffusion PDE, Fourier eigenmodes, series and partial-sum solutions, regularity-based $O(|\eta|^{-p})$ decay, $p \ge 1$ absolute/uniform convergence, and the smooth $1$-periodic bump initial datum (Sections 2.1 and 5);
  - uniform periodic spatial grids, odd-width centered local Lagrange stencils, circulant differentiation matrices, unitary DFT diagonalization, aliased sampled modal expansions, and second-order centered-difference spectral properties (Sections 2.2 and 5);
  - explicit $s$-step Adams–Bashforth quadrature weights, polynomial exactness, zero-stability, order-$s$ consistency, and $O(h_t^{s+1})$ local / $O(h_t^s)$ global Banach-space convergence (Section 2.3);
  - companion amplification matrices, eigenvectors, Jordan normal form decompositions, equivalence of power boundedness with the Dahlquist root condition, root-locus boundary curves, unitary modal decoupling, and exact Schur–Cohn stability analyses / critical step sizes for AB-2 and AB-3 (Sections 2.4, 5, and 6);
  - the five-layer recurrent neural network representation (`zetaInput`, `zetaAssign`, `zetaReshape`, `zetaConv`, `zetaAdd`), exact equivalence with semidiscrete multistep rollouts, pure-advection ($\nu = 0$, $s = 2$) instability of centered differences versus stabilization via first-order upwind network weights, recurrent loss $J(\boldsymbol{\omega})$, backpropagation adjoint tables, exact chain-rule Fréchet gradients, and quasi-Newton BFGS updates with $(3/4)$-backtracking line search (Sections 3, 4, 5, and 6).
- **Outside formalization scope**: Narrative introduction and concluding outlook (Sections 1 and 8), qualitative Remark 1 (Section 3), as well as the empirical computational study in Sections 5–7 (the 36,450 MATLAB/BFGS optimization sweep runs, random uniform parameter draws, Table 3 parameter grid, and numerical plots in Figures 2–8).

See `## Formalization Notes` for verified statement discrepancies between the compiled preprint and the formalized mathematics, together with compiling Lean counterexamples and amended statements.

---

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Core Mathematical Content |
|:--- |:--- |:--- |
| [Papers/arxiv_2503_19036.lean](Papers/arxiv_2503_19036/) | All | Top-level umbrella re-exporting all paper modules. |
| [AdvectionDiffusion.lean](Papers/arxiv_2503_19036/AdvectionDiffusion.lean) | Sec. 2.1, Sec. 5 (Eq. 17) | Spatial operator $\mathcal{L} = -c\partial_x + \nu\partial_x^2$, Fourier eigenmodes, modal amplitudes, classical PDE satisfaction for partial sums and infinite series, boundedness ($\nu \ge 0$), uniform decay ($\nu > 0$), and pure translation ($\nu = 0$). |
| [InitialData.lean](Papers/arxiv_2503_19036/InitialData.lean) | Sec. 2.1 (Eq. 3), Sec. 5 (Eqs. 17–18) | Fourier coefficient decay $b_\eta(0) = O(|\eta|^{-p})$ for piecewise-$C^p$ initial data (`PiecewiseContDiffSuccOn`), $p \ge 1$ absolute/uniform convergence via Parseval, `periodicTriangleWave` ($p = 1$) witness, and `C^∞` `periodicBump`. |
| [SpatialCollocation.lean](Papers/arxiv_2503_19036/SpatialCollocation.lean) | Sec. 2.2, Sec. 5 ($D'$) | Umbrella re-exporting periodic spatial collocation and centered-difference submodules. |
| [SpatialCollocation/PeriodicCollocation.lean](Papers/arxiv_2503_19036/SpatialCollocation/PeriodicCollocation.lean) | Sec. 2.2 | Uniform periodic grid, odd-width centered stencils, Lagrange interpolants, circulant differentiation matrix, unitary DFT diagonalization, and aliased modal expansion. |
| [SpatialCollocation/CenteredDifference.lean](Papers/arxiv_2503_19036/SpatialCollocation/CenteredDifference.lean) | Sec. 5 ($D'$) | Second-order centered-difference operator $D'$ (`n = 3`), antisymmetry/symmetry, open left-half-plane spectrum, and literal `+2` stencil witness. |
| [MultistepStability.lean](Papers/arxiv_2503_19036/MultistepStability.lean) | Secs. 2.3, 2.4, 5, 6 | Umbrella re-exporting the Adams–Bashforth, linear-stability, and AB-2/AB-3 submodules. |
| [MultistepStability/AdamsBashforth.lean](Papers/arxiv_2503_19036/MultistepStability/AdamsBashforth.lean) | Sec. 2.3 | Explicit $s$-step Adams–Bashforth quadrature weights, Lagrange exactness, zero-stability, order-$s$ consistency, and Banach-space local/global convergence. |
| [MultistepStability/LinearStability.lean](Papers/arxiv_2503_19036/MultistepStability/LinearStability.lean) | Sec. 2.4 | Scalar/vector multistep recurrences, companion matrix $M(\xi)$, characteristic polynomial and eigenvectors, Jordan normal form, Dahlquist root-condition characterization, root-locus curve, and unitary modal decoupling. |
| [MultistepStability/AB23Stability.lean](Papers/arxiv_2503_19036/MultistepStability/AB23Stability.lean) | Secs. 5, 6 | Quadratic and cubic Schur–Cohn criteria, AB-2 imaginary-axis instability and closedness, AB-3 imaginary-axis threshold $12\sqrt{11}/55$, left-half-plane small-step stability, and critical step sizes $h_{t,N,\nu,2}$ and $h_{t,N,\nu,3}$. |
| [NetworkBackprop.lean](Papers/arxiv_2503_19036/NetworkBackprop.lean) | Secs. 3, 4, 5, 6 | Umbrella re-exporting the five-layer recurrent network architecture and backpropagation/optimization submodules. |
| [NetworkBackprop/Architecture.lean](Papers/arxiv_2503_19036/NetworkBackprop/Architecture.lean) | Secs. 3, 5, 6 | Five-layer recurrent PDE network (`zetaInput`, `zetaAssign`, `zetaReshape`, `zetaConv`, `zetaAdd`), exact equivalence with semidiscrete multistep rollouts, and pure-advection AB-2 stabilization separation (`ab2_advection_network_stabilization_separation`). |
| [NetworkBackprop/BackpropOptimization.lean](Papers/arxiv_2503_19036/NetworkBackprop/BackpropOptimization.lean) | Sec. 4 (Tables 1–2, Eqs. 15–16) | Recurrent loss $J(\boldsymbol{\omega})$, backward adjoint recursions, exact chain-rule Fréchet gradients, transpose-omission analysis, initial scaling $H^{(0)}$, `(3/4)`-backtracking termination, and BFGS curvature/secant preservation. |
