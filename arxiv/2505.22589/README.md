# Formalization of `arXiv:2505.22589v2`: *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Alexey Bychkov and Alexey Litvinov, *"On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models"*, pinned to `arXiv:2505.22589v2` (published as DOI `10.1007/JHEP10(2025)080`, 2025-10-16).

## Source & Attribution

- **Title**: *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models*
- **Author(s)**: Alexey Bychkov, Alexey Litvinov
- **Copyright**: Copyright © 2025 Alexey Bychkov, Alexey Litvinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22589 (`arXiv:2505.22589v2`); DOI: https://doi.org/10.1007/JHEP10(2025)080; arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, algebraic and geometric constructions, and target-space differential-geometric theorems of `arXiv:2505.22589v2` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2505_22589` and are re-exported by `Papers/arxiv_2505_22589.lean`.

In particular:
- Every formalizable mathematical statement in Sections 2 and 3 is proved in full, including an **unconditional all-$N$ proof** (`Papers.arxiv_2505_22589.dualOdd_solvesGeneralizedRicciFlowOn` and `Papers.arxiv_2505_22589.dualOddScaled_solvesGeneralizedRicciFlowOn` for all $m \ge 1$, $N = m + 1 \ge 2$) of the generalized Ricci flow conjecture for $\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ posed in Section 3.3.
- The concluding Section 4 symmetry-breaking remark in `arXiv:2505.22589v2` (Sec. 4, bullet 3) is formalized in `DualRegimeIsometries.lean`, establishing both the target-space $\mathrm{U}(1)^{N-1}$ vs. $\mathrm{U}(1)^N$ Killing-shift and `IsLocalIsometry` reduction on $\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ vs. $\mathrm{YB}\text{-}\mathbb{S}^{2N-1}$ and the Lie-algebraic $\mathbb{Z}_2$ outer reflection of $\mathfrak{so}(2N)$ fixing $\mathfrak{so}(2N-1)$ and dropping the Cartan torus rank from $N$ to $N - 1$.
- Non-mathematical quantum field theory and heuristic remarks in Section 1 and Section 4 (e.g., all-loop quantum integrability expectations, perturbative scattering matrices, and open future directions such as Lagrangian/Lax formulations, coset $\mathbb{Z}_2$-twisted models, or $\hat{D}_N^{(2)}$ trigonometric $R$-matrix identifications) are outside the scope of the formal proofs.
- Nine printed sign, prefactor, scale, indexing, Lax-connection, RG-rate, and $(V, \omega)$-restriction discrepancies in `arXiv:2505.22589v2` are documented collegially in [Formalization Notes](#formalization-notes) with compiling counterexamples, non-vacuous witnesses, and amended theorems in [`Papers/arxiv_2505_22589/Errata.lean`](Papers/arxiv_2505_22589/Errata.lean) and [`Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean).

## Module Overview (Section Mapping)

| Module | Source Coverage (`arXiv:2505.22589v2`) | Summary |
|:--- |:--- |:--- |
| `GeneralizedRicciFlow.lean` | Sec. 2 intro, eq. (2.3) | Coordinate-chart curvature, `SolvesGeneralizedRicciFlowOn`, closed-$B$ reduction, Buscher T-duality involution, and manifold `ricciTensor` / `christoffelSymbol` compatibility |
| `LaxAndMCYBE.lean` | Sec. 2.1–2.2, eqs. (2.4)–(2.33) | PCM & symmetric-space $G/H$ Lax pairs, Einstein Killing–Ricci identity $\mathrm{Ric} = h^\vee G$, Yang–Baxter current flatness $\iff$ `LinearMap.IsMYBE` (`ybPcm_flat_iff_isMYBE`), Drinfeld–Jimbo $r$-matrices, non-split resolvent, and 1-loop RG flows $\kappa(t) = -\tanh(C\hbar t)$ |
| `SausageModel.lean` | Sec. 2.3, eqs. (2.38)–(2.48) | $\mathrm{O}(3)$ sausage 1-loop flow ($B=0$ and $B\neq 0$), Buscher T-duality, Toda coordinates, and UV $\epsilon$-expansion |
| `UVConformalPerturbation.lean` | Sec. 2.3, Sec. 3.1–3.2 | Linearized UV operator $-\dot{G} = R + 2\nabla^2\Phi$, multi-exponential graviton perturbations, and unique first-order $(\alpha, \rho)$ solutions for sausage, $\mathrm{O}(4)$, and $\mathrm{O}(6)$ |
| `BowtieRootSystems.lean` | Sec. 2.4, eqs. (2.61)–(2.65); Sec. 3.1–3.2 | Fermionic bowtie Gram matrices, dressed exponents $\boldsymbol{\beta}_{ij}$, Toda duality $b^2 \leftrightarrow -1 - b^2$, $\hat{D}_N^{(2)} \leftrightarrow \hat{D}_N^{(1)}$ and $\hat{B}_N$ affine Cartan matrices (`dynkin1.eps`), and $\mathrm{O}(4)$ basis realizations |
| `SphereDeformation.lean` | Sec. 2.4, eqs. (2.51)–(2.59) | Universal sphere deformation functions `sinProdSq`, `sphereF`, `sphereS`, `sphereS0`, `sphereB` (with logarithmic derivative identity `sphereB_eq_neg_half_I_mul_deriv_log_sphereS`), and diagonal curvature/flux reductions |
| `SphereFlowCalculus.lean` | Sec. 2.4, Sec. 3.3 | Abstract `SphereChart` framework, open regular locus, and first-order metric/flux/dilaton contractions |
| `SphereFlowDerivatives.lean` | Sec. 2.4, Sec. 3.3 | Second-order polar/chart symbolic derivatives and `HasDerivAt` identities on `SphereChart.regSet` |
| `SphereFlowEngine.lean` | Sec. 2.4, Sec. 3.3 | Telescoping and off-diagonal generalized Ricci flow engine on `SphereChart.regSet`, plus coordinate-permutation invariance |
| `GeneralSpheresFlow.lean` | Sec. 2.4, eqs. (2.51)–(2.60); Sec. 3.3, eqs. (3.42)–(3.44) | All-$N$ generalized Ricci flow proofs for $\mathrm{YB}\text{-}\mathbb{S}^{2N}$, $\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$, and $\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ (unscaled and $4\times$-scaled) |
| `EllipticAmplitude.lean` | Sec. 3.1–3.2 | Imaginary-argument Jacobi amplitude `imaginaryJacobiAm`, pendulum ODE, Legendre-$F$ inversion, UV asymptotics, and shared Buscher elliptic blocks |
| `O4DualElliptic.lean` | Sec. 3.1, eqs. (3.1)–(3.25) | Exact $\mathrm{O}(4)$ elliptic metric, T-duality to $x_3$, analytic pullback to $\mathrm{dual}\text{-}\mathbb{S}^3$ + closed exact $B$-gauge form, and UV limit $\phi(t) \to 1$ |
| `DualS3Flow.lean` | Sec. 3.1, eqs. (3.21)–(3.25) | Exact/closed $B$-gauge invariance and generalized Ricci flow for $\mathrm{dual}\text{-}\mathbb{S}^3$ (unscaled, $4\times$-scaled, and exact-gauge pullback) |
| `O6DualElliptic.lean` | Sec. 3.2, eqs. (3.26)–(3.41) | Exact $\mathrm{O}(6)$ elliptic metric, commuting double T-duality, exact $B$-gauge 1-form, analytic pullback to $\mathrm{dual}\text{-}\mathbb{S}^5$, and UV limit $\phi(t) \to 1$ |
| `DualS5Flow.lean` | Sec. 3.2, eqs. (3.39)–(3.41) | $\mathrm{dual}\text{-}\mathbb{S}^5$ generalized Ricci flow (unscaled and $4\times$-scaled) via coordinate permutation from `dualOddMetric 2` |
| `DualS5Gauge.lean` | Sec. 3.2, eqs. (3.39)–(3.40) | Gauge-compensated generalized Ricci flow for the exact $\mathrm{O}(6)$ dual pullback (`o6Dual_coord_pullback`) |
| `DualSpheresDiagrams.lean` | Sec. 2.4, Sec. 3.1–3.3, eqs. (3.25), (3.41)–(3.43) | Coordinate erasure $\mathrm{YB}\text{-}\mathbb{S}^{2N+1} \to \mathrm{YB}\text{-}\mathbb{S}^{2N}$ and restriction diagrams $\mathrm{YB}\text{-}\mathbb{S}^5 \to \mathrm{dual}\text{-}\mathbb{S}^3$, $\mathrm{YB}\text{-}\mathbb{S}^7 \to \mathrm{dual}\text{-}\mathbb{S}^5$, and general $\mathrm{YB}\text{-}\mathbb{S}^{2m+3} \to \mathrm{dual}\text{-}\mathbb{S}^{2m+1}$ |
| `DualRegimeIsometries.lean` | Sec. 4, bullet 3 | Target-space $\mathrm{U}(1)^{N-1}$ vs. $\mathrm{U}(1)^N$ coordinate-shift Killing vectors and global `IsLocalIsometry` translations on `dualOddNondegenMetric` vs. `ybOddNondegenMetric`, plus $\mathbb{Z}_2$ outer reflection `soOuterReflection` on $\mathfrak{so}(2N)$ fixing $\mathfrak{so}(2N-1)$ and dropping Cartan torus rank from $N$ to $N - 1$ |
| `Errata.lean` | Sec. 2.2–2.4, Sec. 3.1–3.3 | Compiling counterexamples on genuine carriers and sharp amended theorems for items 1–7 (including right-arrow $(V, \omega)$ restrictions) in `## Formalization Notes` |
| `LaxAndDiagramErrata.lean` | Sec. 2.1–2.2, eqs. (2.9)–(2.10), (2.30)–(2.31); Sec. 3.1–3.2, eqs. (3.25), (3.41) | Compiling counterexamples and non-vacuous witnesses for items 7 (left-arrow $(V, \omega)$ restrictions), 8 (PCM Einstein scale and RG ODE), and 9 (YB-$G/H$ Lax connection) in `## Formalization Notes` |

## Formalization Notes

This section records the nine mathematical statement and formula discrepancies observed in Alexey Bychkov and Alexey Litvinov, *"On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models"* (`arXiv:2505.22589v2`, DOI `10.1007/JHEP10(2025)080`), along with the corresponding compiling counterexamples, non-vacuous witnesses, and amended theorems proved under standard Lean axioms in [`Papers/arxiv_2505_22589/Errata.lean`](Papers/arxiv_2505_22589/Errata.lean) and [`Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean).

---

### 1. Modified Classical Yang–Baxter Equation Sign and Resolvent Series (`arXiv:2505.22589v2`, Sec. 2.2, eqs. (2.23) and (2.25))

- **Location**: Sec. 2.2, eq. (2.23) and eq. (2.25).
- **Note**:
  1. Equation (2.23) writes `[R X, R Y] + R([X, R Y] + [R X, Y]) + c^2 [X, Y] = 0` with a `+` sign on the middle `R(...)` term. With this sign, the Cartan–Weyl Drinfeld–Jimbo operator `R(E_{±α}) = ±c E_{±α}`, `R(H_i) = 0` of eq. (2.24) fails eq. (2.23), and eq. (2.23) does not match flatness of the deformed currents $J_\pm$ in eq. (2.22). The amended relation is `[R X, R Y] - R([X, R Y] + [R X, Y]) + c^2 [X, Y] = 0`.
  2. In eq. (2.25), the geometric series for $(1 - \eta R)^{-1}$ when $R^3 = -R$ is written $\sum_{k=0}^{+\infty} \eta^{2k} R^2 + \sum_{k=0}^{+\infty} (-1)^k \eta^{2k+1} R$, omitting the identity term $1$ (and alternating sign $(-1)^{k-1}$ for $k \ge 1$ on $R^2$): at $\eta = 0$, the printed sum evaluates to $R^2 \neq 1$.
- **Lean Counterexamples & Amended Theorems**:
  - `Papers.arxiv_2505_22589.drinfeldJimboSl2_fails_paperMCYBE` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) evaluates `paperMCYBE (1 ^ 2)` on `(EPlus, H)` in $\mathfrak{sl}_2(\mathbb{C})$ for `drinfeldJimboSl2 1`, obtaining `(-4 : ℂ) • EPlus ≠ 0`, while confirming `LinearMap.IsMYBE` (`- R(...)`) holds. (The general flatness equivalence with the amended sign is proved in `Papers.arxiv_2505_22589.ybPcm_flat_iff_isMYBE` in [`LaxAndMCYBE.lean`](Papers/arxiv_2505_22589/LaxAndMCYBE.lean).)
  - `Papers.arxiv_2505_22589.nonSplitSeries_at_zero_vs_resolvent` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) shows `(R ^ 2) H = 0` for $H \neq 0$ in $\mathfrak{sl}_2(\mathbb{C})$ when $R = \mathrm{drinfeldJimboSl2}(i)$ satisfies $R^3 = -R$, whereas `nonSplitResolvent η R = 1 + (η ^ 2 / (1 + η ^ 2)) • R ^ 2 + (η / (1 + η ^ 2)) • R` is the exact two-sided inverse of `1 - η • R` whenever `1 + η ^ 2 ≠ 0`.

---

### 2. Sausage Model Toda Coordinate Shift Sign (`arXiv:2505.22589v2`, Sec. 2.3, eq. (2.43))

- **Location**: Sec. 2.3, eq. (2.43) (eq. (2.38) also prints $\theta_1, \phi_1$ in place of $\theta, \phi$ inside the $B$-field).
- **Note**: Equation (2.43) states the coordinate change $\phi \mapsto \phi + \frac{i}{2}\log\sinh^2 y$, $\theta \mapsto \arcsin\coth y$ transforms the T-dual sausage metric eq. (2.39) into eq. (2.44). With the `+` sign, the pullback produces the opposite off-diagonal entry $G_{y\phi}$ (with Jacobian entries $+i s_\theta$ instead of $-i s_\theta$). The transformation yielding eq. (2.44) is $\phi \mapsto \phi - \frac{i}{2}\log\sinh^2 y$.
- **Lean Counterexample & Amended Theorem**:
  - `Papers.arxiv_2505_22589.sausageToda_paper_sign_vs_repaired` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) proves at $\kappa = 1$, $X = (1, 0)$ that the pullback with the printed `+` shift (`Jplus`) disagrees with `sausageTodaMetric 1 X` at entry `(0, 1)`, while the repaired `-` shift (`Jminus`) recovers `sausageTodaMetric κ X` identically for all $\kappa \neq 0$.

---

### 3. Sphere $B$-Field Logarithmic Derivative Prefactor (`arXiv:2505.22589v2`, Sec. 2.4, eq. (2.54))

- **Location**: Sec. 2.4, eq. (2.54).
- **Note**: The middle expression in eq. (2.54) writes $b_k(\boldsymbol{\theta}) = -\frac{i\kappa^2}{2}\partial_{\theta_k}\log S_k(\boldsymbol{\theta})$. Because $S_k(\boldsymbol{\theta}) = \kappa(\prod_{j<k}\sin^2\theta_j)/(1 - \kappa^2(\prod_{j<k}\sin^4\theta_j)\sin^2\theta_k)$, differentiating $\log S_k$ with respect to $\theta_k$ yields the $\kappa^2$-factor from the denominator directly; multiplying again by $-\frac{i\kappa^2}{2}$ gives an extraneous factor of $\kappa^2$ relative to the right-hand side of eq. (2.54). The exact relation is $b_k(\boldsymbol{\theta}) = -\frac{i}{2}\partial_{\theta_k}\log S_k(\boldsymbol{\theta})$.
- **Lean Counterexample & Amended Theorem**:
  - `Papers.arxiv_2505_22589.sphereB_paper_logDeriv_fails` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) exhibits $N = 2$, $\kappa = 1/2$, $\theta = (\pi/4, \pi/4)$, $k = 0$ where `-(Complex.I * κ^2 / 2) * deriv (log ∘ sphereS)` differs from `sphereB 2 κ θ 0`, while `Papers.arxiv_2505_22589.sphereB_eq_neg_half_I_mul_deriv_log_sphereS` ([`SphereDeformation.lean`](Papers/arxiv_2505_22589/SphereDeformation.lean)) proves the amended identity with prefactor `-(Complex.I / 2)` for all $N$, $\kappa \neq 0$, and regular $\boldsymbol{\theta}$.

---

### 4. Yang–Baxter Even vs. Odd Sphere $V, \omega$, Sign of $\omega$, and RG Rate (`arXiv:2505.22589v2`, Sec. 2.4, eqs. (2.55)–(2.60))

- **Location**: Sec. 2.4, eqs. (2.55)–(2.56), eqs. (2.57)–(2.58), and eq. (2.60).
- **Note**: Three discrepancies appear in eqs. (2.55)–(2.60) of `arXiv:2505.22589v2`:
  1. Equations (2.55)–(2.56) reverse the polar index in $\cot(\theta_{N-k+1})((k-1)F_1 - \sum_{j=2}^k F_j)\,d\theta_k$ (and similarly in $V_{\mathbb{S}^{2N+1}}$), which fails generalized Ricci flow for $N \ge 2$. The amended components are
     $$V_{\mathbb{S}^{2N}, k} = 2\cot\theta_k\sum_{j=k+1}^N (F_j - F_k), \qquad V_{\mathbb{S}^{2N+1}, k} = \cot\theta_k\Big(1 - F_k + 2\sum_{j=k+1}^N (F_j - F_k)\Big).$$
  2. Equations (2.57)–(2.58) carry the overall prefactor $-i\kappa$ (opposite sign relative to the $b_k$ convention in eq. (2.54), and also print upper summation limit $n$ instead of $N$). Using $-i\kappa$ violates the $B$-field flow equation on both $\mathbb{S}^2$ and $\mathbb{S}^3$, whereas $+i\kappa$ solves the flow for all $N \ge 1$.
  3. Equation (2.60) writes $\kappa(t) = -\tanh((N - 2)t)$ (corresponding to $h^\vee_{\mathrm{SO}(N)} = N - 2$ for $N \ge 4$, which gives $\kappa \equiv 0$ for $\mathbb{S}^4$ at $N = 2$ if substituted directly into the $\mathbb{S}^{2N}$ dimension convention). For $\mathrm{YB}\text{-}\mathbb{S}^D = \mathrm{SO}(D+1)/\mathrm{SO}(D)$ at $\hbar = 1$, the dual Coxeter rate is $h^\vee_{\mathrm{SO}(D+1)} = D - 1$, i.e., $2N - 1$ for $\mathbb{S}^{2N}$ and $2N$ for $\mathbb{S}^{2N+1}$.
- **Lean Counterexamples & Amended Theorems**:
  - `Papers.arxiv_2505_22589.yb_even_odd_V_and_omega_errata` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) proves at $N = 2$ that `paperYBEvenV 2` (eq. (2.55)) and `paperYBOddV 2` (eq. (2.56)) disagree with `ybEvenV 2` / `ybOddV 2` and fail `SolvesGeneralizedRicciFlowAt`, and that `-ybEvenOmega 1` on $\mathbb{S}^2$ and `-ybOddOmega 1` on $\mathbb{S}^3$ also fail `SolvesGeneralizedRicciFlowAt`.
  - `Papers.arxiv_2505_22589.ybEven_paper_rate_fails` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) proves `kappaRG ((2 : ℝ) - 2) 1 t = 0` identically and shows a mismatched RG rate (`r = 2` on $\mathbb{S}^2$) violates `SolvesGeneralizedRicciFlowAt`, while `Papers.arxiv_2505_22589.ybEven_solvesGeneralizedRicciFlowOn` and `Papers.arxiv_2505_22589.ybOdd_solvesGeneralizedRicciFlowOn` ([`GeneralSpheresFlow.lean`](Papers/arxiv_2505_22589/GeneralSpheresFlow.lean)) establish the all-$N$ flow with rates $2N - 1$ and $2N$.

---

### 5. $\mathrm{O}(2N)$ Bowtie Diagram Right-Leaf Labels (`arXiv:2505.22589v2`, Sec. 2.4, eqs. (2.63)–(2.64))

- **Location**: Sec. 2.4, eq. (2.63) and eq. (2.64).
- **Note**: The diagram in eq. (2.63) specifies $2N$ fermionic roots with $2N - 4$ spine nodes between the two outer pairs, so the $2N$ nodes are $\boldsymbol{\alpha}_1, \dots, \boldsymbol{\alpha}_{2N}$; however, the rightmost pair of leaves in the figure is labeled $\boldsymbol{\alpha}_{2N+1}, \boldsymbol{\alpha}_{2N+2}$ instead of $\boldsymbol{\alpha}_{2N-1}, \boldsymbol{\alpha}_{2N}$. (Similarly, eq. (2.64) uses lowercase $2n, 2n+1$ for the right leaves of $\mathrm{O}(2N+1)$.)
- **Lean Counterexample & Amended Theorem**:
  - `Papers.arxiv_2505_22589.bowtieGramEven_node_count_and_o6_indexing` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) verifies the `2 + (2 * N - 4) + 2 = 2 * N` node count on `Fin (2 * N)`, the right-leaf pairings of `bowtieGramEven N bSq` at 0-based indices `2N - 3`, `2N - 2`, `2N - 1` (1-based `2N - 2, 2N - 1, 2N`), and the $N = 3$ ($\mathrm{O}(6)$) realization of $\hat{D}_3^{(2)}$ and $\hat{D}_3^{(1)} = \hat{A}_3$.

---

### 6. First-Order $\mathrm{O}(4)$ Dual UV Dilaton Slope (`arXiv:2505.22589v2`, Sec. 3.1, eq. (3.15))

- **Location**: Sec. 3.1, eq. (3.15).
- **Note**: For the dual $\mathrm{O}(4)$ first-order UV metric perturbation eqs. (3.13)–(3.14), eq. (3.15) reports $\alpha = 1$ and $\rho = (0, 0, +i/2)$ as the solution of $-\dot{G}_{\mu\nu} = R_{\mu\nu} + 2\nabla_\mu\nabla_\nu\Phi$. Under the paper's sign conventions, $\rho = (0, 0, +i/2)$ fails the linearized equation (giving $-4 \neq +4$ in the $(0, 0)$ component at $x = 0$), whereas $\rho = (0, 0, -i/2)$ is the unique solution.
- **Lean Counterexample & Amended Theorem**:
  - `Papers.arxiv_2505_22589.o4Dual_uv_paper_sign_pointwise_and_repaired` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) proves the explicit $(0, 0)$ pointwise counterexample at $x = 0$ for $\rho = (0, 0, +i/2)$ alongside the uniqueness equivalence `Papers.arxiv_2505_22589.o4Dual_uv_solution_iff` ([`UVConformalPerturbation.lean`](Papers/arxiv_2505_22589/UVConformalPerturbation.lean)) giving $\alpha = 1$ and $\rho = ![0, 0, -Complex.I / 2]$.

---

### 7. $\mathrm{YB}$ and $\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ Restriction Diagrams for $(V, \omega)$ and Explicit $V$ Formula (`arXiv:2505.22589v2`, Sec. 3.1–3.3, eqs. (3.25) and (3.41)–(3.44))

- **Location**: Sec. 3.1 (prose and diagram eq. (3.25)), Sec. 3.2 (prose and diagram eq. (3.41)), and Sec. 3.3 (eqs. (3.42)–(3.44)).
- **Note**: In `arXiv:2505.22589v2`, eq. (3.44) gives the unscaled running coupling $\kappa_{\mathrm{dual}\text{-}\mathbb{S}^{2N-1}}(t) = \kappa_{\mathrm{YB}\text{-}\mathbb{S}^{2N-1}}(t) = -\tanh((2N - 2)t)$ (matching `Papers.arxiv_2505_22589.dualOdd_solvesGeneralizedRicciFlowOn`; the $4\times$-rescaled fields matching the elliptic pullbacks in eqs. (3.21) and (3.39) evolve at $\kappa(t) = -\tanh\frac{(N - 1)t}{2}$ as proved in `Papers.arxiv_2505_22589.dualOddScaled_solvesGeneralizedRicciFlowOn`), and the left-hand side of eq. (3.43) identifies $(V_{\mathrm{dual}\text{-}\mathbb{S}^{2N-1}}, \omega_{\mathrm{dual}\text{-}\mathbb{S}^{2N-1}})$ with $(V_{\mathrm{YB}\text{-}\mathbb{S}^{2N}}, \omega_{\mathrm{YB}\text{-}\mathbb{S}^{2N}})$ from the even sphere $\mathrm{YB}\text{-}\mathbb{S}^{2N}$ (`Papers.arxiv_2505_22589.ybEven_restrict_to_dualOdd`). Three discrepancies appear in these passages:
  1. **Left restriction arrows** (Sec. 3.1, eq. (3.25) and Sec. 3.2, eq. (3.41)): the prose preceding eqs. (3.25) and (3.41) states that setting $\theta_{N+1} = \pi/2, \phi_{N+1} = \mathrm{const}$ along $\mathrm{YB}\text{-}\mathbb{S}^5 \to \mathrm{YB}\text{-}\mathbb{S}^3$ and $\mathrm{YB}\text{-}\mathbb{S}^7 \to \mathrm{YB}\text{-}\mathbb{S}^5$ restricts not only $(G, B)$ (proved in `Papers.arxiv_2505_22589.ybOdd_restrict_to_ybOdd_pred`) but also $(V, \omega)$. In fact, neither $V$ nor $\omega$ pulls back along these left arrows: $V_{\mathrm{YB}\text{-}\mathbb{S}^{2N+3}}$ receives an extra nonvanishing $2\cot\theta_k(F_{N+1} - F_k)$ term, and $\omega_{\mathrm{YB}\text{-}\mathbb{S}^{2N+3}}$ carries the higher-dimensional coefficient $(2(N+1) - 2k + 2)$ rather than $(2N - 2k + 2)$.
  2. **Right restriction arrows** (Sec. 3.1–3.3, eqs. (3.25), (3.41), and (3.42)): the prose at eqs. (3.25), (3.41), and (3.42) also describes all four fields $(G, B, V, \omega)$ of $\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ as restricting along the right arrows $\to \mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ from the odd sphere $\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$ via $\phi_1 = \mathrm{const}$ and $\chi = \mathrm{const}$. While this holds for $(G, B)$ (`Papers.arxiv_2505_22589.ybOdd_restrict_to_dualOdd`), restricting $(V_{\mathbb{S}^{2N+1}}, \omega_{\mathbb{S}^{2N+1}})$ does not yield $(V_{\mathrm{dual}\text{-}\mathbb{S}^{2N-1}}, \omega_{\mathrm{dual}\text{-}\mathbb{S}^{2N-1}})$; instead, $(V, \omega)$ restrict from the **even** sphere $\mathrm{YB}\text{-}\mathbb{S}^{2N}$ upon dropping $\phi_1$.
  3. **Explicit eq. (3.43) formula**: the explicit right-hand side of eq. (3.43) retains the polar-index-reversed $V$ formula from eq. (2.55) (which fails generalized Ricci flow at $N = 2$) as well as the $-i\kappa$ prefactor and upper summation limit $n$ in $\omega$ from eq. (2.57).
- **Lean Counterexamples & Amended Theorems**:
  - `Papers.arxiv_2505_22589.ybOdd_leftArrow_V_omega_errata` ([`LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean)) proves that pulling back `(ybOddV, ybOddOmega)` along the left restriction arrows $\mathrm{YB}\text{-}\mathbb{S}^5 \to \mathrm{YB}\text{-}\mathbb{S}^3$ and $\mathrm{YB}\text{-}\mathbb{S}^7 \to \mathrm{YB}\text{-}\mathbb{S}^5$ fails for both $V$ and $\omega$ at $(\theta_k = \pi/4, t = -1)$.
  - `Papers.arxiv_2505_22589.ybEven_restrict_to_dualOdd` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) proves all four fields `(G, B, V, omega)` of `dualOdd` ($N = m + 1$) match the restriction of **even** `ybEven (m + 1)` upon dropping $\phi_1$.
  - `Papers.arxiv_2505_22589.dualSpheres_V_omega_errata` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) proves that restricting `(ybOddV, ybOddOmega)` along the right arrows $\to \mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ from $\mathrm{YB}\text{-}\mathbb{S}^5$ and $\mathrm{YB}\text{-}\mathbb{S}^7$ differs from `(dualS3V, dualS3Omega)` and `(dualS5V, dualS5Omega)`.
  - `Papers.arxiv_2505_22589.dualS3_paper_V_fails` ([`Errata.lean`](Papers/arxiv_2505_22589/Errata.lean)) refutes the explicit right-hand side of eq. (3.43) for $V$ at $N = 2$ ($\mathrm{dual}\text{-}\mathbb{S}^3$), showing `paperDualOddV 1` fails `SolvesGeneralizedRicciFlowAt`, while `Papers.arxiv_2505_22589.dualOdd_solvesGeneralizedRicciFlowOn` and `Papers.arxiv_2505_22589.dualOddScaled_solvesGeneralizedRicciFlowOn` ([`GeneralSpheresFlow.lean`](Papers/arxiv_2505_22589/GeneralSpheresFlow.lean)) prove the all-$N$ unscaled and $4\times$-scaled flows.

---

### 8. PCM Einstein Scaling and 1-Loop RG Flow ODE (`arXiv:2505.22589v2`, Sec. 2.1, eqs. (2.9)–(2.10))

- **Location**: Sec. 2.1, eqs. (2.9)–(2.10).
- **Note**:
  1. Equation (2.9) states that $ds^2 = -\frac{1}{\lambda^2}\mathrm{Tr}(g^{-1}dg\,g^{-1}dg) \Rightarrow R_{\mu\nu} = h^\vee(G)\cdot G_{\mu\nu}$. Because the Ricci tensor is invariant under constant metric rescalings $G_{\mu\nu} = \lambda^{-2} G_{\mu\nu}^{(0)}$, we have $R_{\mu\nu} = R_{\mu\nu}^{(0)} = h^\vee(G) G_{\mu\nu}^{(0)} = (h^\vee(G)\lambda^2)\cdot G_{\mu\nu}$, so $R_{\mu\nu} = h^\vee(G)\cdot G_{\mu\nu}$ fails whenever $\lambda^2 \neq 1$ (and $h^\vee(G) \neq 0$).
  2. Equation (2.10) writes $\frac{d}{dt}(\lambda^{-2}) = h^\vee(G) \Rightarrow \lambda^{-2}(t) = -h^\vee(G)\cdot t$, missing the minus sign on the differential equation: differentiating $\lambda^{-2}(t) = -h^\vee(G)\cdot t$ gives $\frac{d}{dt}(\lambda^{-2}) = -h^\vee(G)$ (equivalently $-\frac{d}{dt}(\lambda^{-2}) = h^\vee(G)$, matching $-\dot{G}_{\mu\nu} = R_{\mu\nu}$ in eq. (2.8) and UV asymptotic freedom $\lambda^2(t) \to 0$ as $t \to -\infty$ when $h^\vee(G) > 0$).
- **Lean Counterexamples & Amended Theorems**:
  - `Papers.arxiv_2505_22589.pcm_paper_rg_ode_fails` and `Papers.arxiv_2505_22589.pcm_paper_rg_ode_su2_witness` ([`LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean)) prove $\frac{d}{dt}\big(\mathrm{pcmRunningCouplingSq}(h^\vee, t)^{-1}\big) = -h^\vee \neq +h^\vee$ for all $h^\vee \neq 0$, with an explicit $\mathrm{SU}(2)$ ($h^\vee = 2$, $t = -1$) witness, matching the amended identity `Papers.arxiv_2505_22589.neg_deriv_inv_pcmRunningCouplingSq` ([`LaxAndMCYBE.lean`](Papers/arxiv_2505_22589/LaxAndMCYBE.lean)).
  - `Papers.arxiv_2505_22589.pcm_paper_einstein_fails_of_lamSq_ne_one` and `Papers.arxiv_2505_22589.pcm_s3_rescaled_einstein_fails` ([`LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean)) refute $R_{\mu\nu} = h^\vee(G) G_{\mu\nu}$ for $\lambda^2 \neq 1$ both on general Lie groups and explicitly on rescaled $\mathbb{S}^3$ with $G = \lambda^{-2} g_{\mathbb{S}^3}$ ($h^\vee = 2$, $\lambda^2 = 2$), complementing the general rescaled identity $\mathrm{Ric}_1 = (h^\vee \lambda^2) G_1$ in `Papers.arxiv_2505_22589.pcm_ricciTensor_one_einstein` ([`LaxAndMCYBE.lean`](Papers/arxiv_2505_22589/LaxAndMCYBE.lean)).

---

### 9. Yang–Baxter $G/H$ Symmetric-Space Lax Connection (`arXiv:2505.22589v2`, Sec. 2.2, eqs. (2.30)–(2.31))

- **Location**: Sec. 2.2, eqs. (2.30)–(2.31).
- **Note**: Equations (2.30)–(2.31) print $L_\pm(z) = A_\pm + \sqrt{1 - \kappa^2}\frac{J_\pm}{1 \mp z}$ with $J_\pm = (1 \pm \eta R_g)^{-1} j_\pm$, omitting the Delduc–Magro–Vicedo Möbius numerator $(1 \pm z)$ (the repaired Lax components are $B_\pm + \mu \frac{1 \pm z}{1 \mp z} K_\pm$ with $\mu = \sqrt{1 - \kappa^2}$, recovering the undeformed symmetric-space Lax pair at $\kappa = 0$) and applying $(1 \pm \eta R_g)^{-1}$ to the full current $j_\pm$ instead of projecting onto the $\mathfrak{m}$-part $K_\pm$ of $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$. With eqs. (2.30)–(2.31) as printed, zero curvature fails on $\mathrm{SO}(3)/\mathrm{SO}(2)$ even at $\kappa = 0$.
- **Lean Counterexamples & Amended Theorems**:
  - `Papers.arxiv_2505_22589.ybSymm_paperLax_fails_nonflat` ([`LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean)) proves that `(ybSymmLaxPlus 2 κ 0 KPlus, ybSymmLaxMinus 2 κ 0 KMinus)` is non-flat at $z = 2$ for every $|\kappa| < 1$ (and at $\kappa = 0$ under both natural derivative conventions) on the $\mathrm{SO}(3)/\mathrm{SO}(2)$ solution of `Papers.arxiv_2505_22589.ybSymm_dmvLax_so3_witness` ([`LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean)).
  - `Papers.arxiv_2505_22589.ybSymm_dmvLax_so3_witness` ([`LaxAndDiagramErrata.lean`](Papers/arxiv_2505_22589/LaxAndDiagramErrata.lean)) simultaneously exhibits a non-vacuous $\mathrm{SO}(3)/\mathrm{SO}(2)$ solution where the repaired Delduc–Magro–Vicedo Lax pair (`Papers.arxiv_2505_22589.ybSymm_dmvLax_flat_iff` in [`LaxAndMCYBE.lean`](Papers/arxiv_2505_22589/LaxAndMCYBE.lean)) is flat for all $z \neq \pm 1$.
