# One-Shot Transfer Learning for Nonlinear PDEs with Perturbative PINNs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical methodology, perturbative PDE expansion, multi-head
physics-informed neural network (MH-PINN) collocation framework, closed-form one-shot transfer
learning adaptation, derivative-dependent jet extension, and canonical reaction-diffusion, wave,
and convective PDE benchmarks from `arXiv:2511.11137v1`.

## Formalization Notes

This file records three typographical discrepancies observed in printed equations of the compiled
source `arXiv:2511.11137v1` (*"One-Shot Transfer Learning for Nonlinear PDEs with Perturbative
PINNs"*, Samuel Auroy and Pavlos Protopapas, `final_version.tex`), together with Lean 4
counterexamples satisfying the paper's standing assumptions and the amended statements proved in
`Papers.arxiv_2511_11137`.

---

## Source & Attribution

- **Title**: *One-Shot Transfer Learning for Nonlinear PDEs with Perturbative PINNs*
- **Author(s)**: Samuel Auroy, Pavlos Protopapas
- **Copyright**: Copyright © 2025 Samuel Auroy, Pavlos Protopapas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11137 (`arXiv:2511.11137v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algebraic and differential identities, variational optimization
results, asymptotic remainder estimates, operator-perturbation extensions, and canonical PDE
specializations in the paper are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2511_11137`:

- **Formalized analytically**:
  - Order-$n$ variable-coefficient two-dimensional linear differential operators $\mathcal{D}$ on
    smooth space-time fields, mixed-partial symmetry, and polynomial nonlinear perturbations
    $\mathcal{D} u + \varepsilon P(u) = f(x, t)$ (Section 2).
  - Truncated power-series expansions $u_{[p]} = \sum_{i=0}^p \varepsilon^i u_i$, repaired
    multinomial forcing hierarchy $f_j$, strict lower-order causality ($f_j$ depends only on $u_i$
    for $i < j$), truncation-order invariance, necessary and sufficient equivalence between the
    $p + 1$ linear PDEs and divisibility of the nonlinear PDE residual by $\varepsilon^{p+1}$,
    explicit $O(|\varepsilon|^{p+1})$ error bounds in terms of $\varepsilon$, mode amplitude, and
    polynomial degree, and preservation of inhomogeneous zeroth-order / homogeneous higher-order
    initial and boundary conditions (Subsection 2.1 and Section 4).
  - Multi-Head PINN realizations built on feedforward `NeuralNetwork.ANN` chains, smoothness of
    shared latent activations $H(x, t)$ and linear head readouts $u_k(x, t) = H(x, t) W_k$,
    commutation $\mathcal{D}(H W) = (\mathcal{D} H) W$, and single- and multi-head collocation
    losses for Dirichlet, Neumann, and initial-velocity traces, including the repaired $K$-head
    average (Subsection 2.2).
  - Closed-form one-shot transfer learning via the normal matrix
    $M = w_{\mathrm{pde}} \mathcal{D}_H^\top \mathcal{D}_H + w_{\mathrm{IC}} H_0^\top H_0 +
    w_{\mathrm{BC}} \sum_{\mu \in \{L, R\}} H_\mu^\top H_\mu$: task-invariance of $M$ and $M^{-1}$
    with respect to $(f^*, g^*, B^*)$, symmetry and positive semidefiniteness, individual-term and
    global convexity of the transfer loss, exact Fréchet derivative $\nabla \mathcal{L}(W) =
    2(M W - b^*)$, equivalence between stationarity, the normal equations, and global optimality,
    characterization of $M \succ 0$ via triviality of the joint collocation kernel, unique strict
    global optimality of $W^* = M^{-1} b^*$, recursive perturbative one-shot transfer reusing
    $M^{-1}$ across all perturbation orders for both Dirichlet and general derivative-trace
    (Neumann / initial-velocity) formulations, latent-subspace closure, and exact recovery on
    latent-realizable hierarchies (Subsection 2.3 and Appendix Subsection 6.5).
  - Transfer across slightly perturbed linear differential operators $\mathcal{D} + \varepsilon
    \mathcal{E}$ reducing to a frozen-$\mathcal{D}$ linear hierarchy with exact $O(\varepsilon^{p+1})$
    residual divisibility and a KPP–Fisher diffusivity-perturbation specialization, alongside
    multivariate derivative-jet polynomial nonlinearities $Q(u, \partial^{\beta_1} u, \dots,
    \partial^{\beta_s} u)$ applied to the perturbative viscous Burgers equation
    $\partial_t u - \nu \partial_{xx} u + \varepsilon u \partial_x u = f$ (Section 4).
  - Generalized KPP–Fisher reaction-diffusion equations
    $\partial_t u - D \partial_{xx} u - \varepsilon u^{n_1}(1 - u^{n_2}) = f$ (reduction to
    $\mathcal{D} u + \varepsilon P(u) = f$, canonical bridge to `TauCeti.PDE.IsFisherKPP` for
    $n_1 = 1, n_2 \ge 1$ with sharpness at $n_1 \ge 2$, equilibria $0$ and $1$, smooth
    logistic-pulse initial condition $h_\kappa(x)$, benchmark configurations, and explicit
    space-time hierarchy solutions) and perturbed cubic wave equations
    $\partial_{tt} u - c^2 \partial_{xx} u + \varepsilon(u - \frac{1}{6} u^3) = f$ with
    displacement and velocity Cauchy data and multi-order perturbative velocity-trace one-shot
    transfer (Section 3 and Appendix Subsections 6.1 and 6.5).
- **Outside deductive scope**: Empirical PyTorch Adam training runs (50,000 epochs), CPU wall-clock
  timings (`0.1489 s` vs. `0.162 s`), and numerical SciPy `solve_ivp` method-of-lines comparison
  plots in Section 3 and Appendix Subsections 6.2–6.5.

## Module Layout

| Module | Paper Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2511.11137/PerturbativePDE.lean` | Section 2, Subsection 2.1, Section 4 | `partialDeriv2D`, `LinearPDEOp`, `polyPerturbation`, `truncExpansion`, `pertForcing`, `pertForcing_congr_lt`, `isPerturbativeHierarchySol_iff_exists_poly_residual`, `abs_nonlinearPDEResidual_truncExpansion_le`, IC/BC preservation, `jetPertForcing`, `jetNonlinearPDEResidual_truncExpansion_eq` |
| `Papers/arxiv-2511.11137/InitialProfiles.lean` | Appendix Subsection 6.1 | `logisticStepUp`, `logisticStepDown`, `kppTargetStep`, `kppInitialProfile`, `kppInitialProfile20`, $C^\infty$ smoothness, $(0, 1)$ bounds, $\kappa \to \infty$ four-region convergence `tendsto_kppInitialProfile_kppTargetStep`, benchmark `PDEInstanceData` |
| `Papers/arxiv-2511.11137/OneShotTransfer.lean` | Subsections 2.2 & 2.3 | `MultiHeadPINN`, `eval_headOutput`, `singleHeadDirichletLoss`, `multiHeadDirichletLoss`, `DerivativeTraceCondition`, `transferLoss`, `transferMatrix`, `oneShotWeights`, `convexOn_transferLoss`, `hasFDerivAt_transferLoss`, `posDef_transferMatrix_iff`, `transferLoss_oneShotWeights_lt`, `perturbativeOneShotSol`, `canonicalDeepTanhPINN` |
| `Papers/arxiv-2511.11137/GeneralPerturbativeTransfer.lean` | Subsections 2.2, 2.3 & Appendix 6.5 | `printedMultiHeadAvg`, `erratum_printedMultiHeadAvg_const`, `convexOn_quadraticResidual`, full `GeneralTraceTransfer` normal-equation/uniqueness API, `generalPerturbativeOneShotWeights`, `generalPerturbativeOneShotSol`, `generalPerturbativeOneShotSol_eq_of_latent_hierarchy` |
| `Papers/arxiv-2511.11137/CanonicalPDEs.lean` | Section 3, Section 4, Appendix Subsection 6.5 | `kppLinearOp`, `kppPolyCoeff`, `kppReaction`, `isFisherKPP_kppReaction`, `not_isFisherKPP_kppReaction_of_two_le`, `nonlinearPDEResidual_kppFisher_eq`, `kppFisher_nonneg_const_sol_iff`, `kppTrigMode`, `kppPolyMode`, `waveLinearOp`, `cubicWavePolyCoeff`, `waveCauchyMode`, `waveSpacetimeMode`, `jetNonlinearPDEResidual_burgers_eq_viscousBurgersResidual` |
| `Papers/arxiv-2511.11137/OperatorPerturbation.lean` | Section 4 | `LinearPDEOp.addOp`, `LinearPDEOp.smulOp`, `opPertOp`, `opPertForcing`, `opPertPDEResidual_truncExpansion_eq`, `isOpPertHierarchySol_iff_exists_poly_residual`, `abs_opPertPDEResidual_truncExpansion_le`, `diffusivityPertOp`, `kppDiffPertMode` |
| `Papers/arxiv-2511.11137/Synthesis.lean` | Sections 2–4 & Appendix | End-to-end joint theorems `kppFisher_perturbative_oneShot_exact_recovery`, `deepTanhPINN_kppFirstExample_and_various_transfer`, `deepTanhPINN_cubicWave_velocityTrace_transfer`, `deepTanhPINN_cubicWave_perturbative_velocityTrace_transfer`, `cubicWave_perturbative_oneShot_exact_recovery`, and `kppFisher_operatorPerturbation_and_canonicalKPP_synthesis` |
| `Papers/arxiv-2511.11137.lean` | Full paper | Top-level re-export umbrella for `Papers.arxiv_2511_11137` |

## 1. Omitted $k_0!$ Factor in Multinomial Denominators (Section 2.1, Equations (4) and (6))

- **Source location (`arXiv:2511.11137v1`)**: `final_version.tex`, Subsection 2.1,
  Equation (4) (lines 106–112) and Equation (6) (lines 120–126).
- **Printed formula**: In expanding $\left(\sum_{i=0}^p \varepsilon^i u_i\right)^l$ over
  $k_0 + k_1 + \dots + k_p = l$, both Equation (4) and Equation (6) write the coefficient as
  $$\frac{l!}{k_1! k_2! \ldots k_p!},$$
  omitting $k_0!$ from the denominator.
- **Note**: Whenever $k_0 \ge 2$ — in particular at first perturbation order
  $j = 1$ ($\sum_{i=0}^p i k_i = 0$, which forces $k_1 = \dots = k_p = 0$ and $k_0 = l$) for any
  polynomial term of degree $l \ge 2$ — omitting $k_0!$ multiplies the corresponding term by
  $k_0! = l! \ge 2$. Under the KPP–Fisher nonlinearity $P(u) = -u + u^2$ ($m = 2$, $P_0 = 0$,
  $P_1 = -1$, $P_2 = 1$, satisfying $|P_l| \le 1$ and $P_l \le 1$), perturbation parameter
  $\varepsilon = 1/2 \in (0, 1)$, truncation order $p = 1$, and smooth profiles $u_0 \equiv 1/2$,
  $u_1 \equiv 0$, the true perturbation value is $\varepsilon P(u_0 + \varepsilon u_1) = -1/8$ and
  the true first-order forcing is $f_1 = -P(u_0) = 1/4$, whereas the printed coefficient produces
  $0$ for both quantities (`printedMultinomialCoeff_eq_mul_multinomial`,
  `erratum_multinomial_missing_k0_factorial` in `PerturbativePDE.lean`).
- **Formalized statement**: Restoring the full multinomial coefficient
  $$\binom{l}{k_0, k_1, \dots, k_p} = \frac{l!}{k_0! k_1! \dots k_p!}$$
  (`Nat.multinomial Finset.univ k`, verified equal to $l! / \prod_{i=0}^p k_i!$ in
  `nat_multinomial_univ_eq_div_prod_factorial`) makes the polynomial substitution identity
  `polyPerturbation_truncExpansion_eq` and the $O(\varepsilon^{p+1})$ hierarchy equivalence
  `isPerturbativeHierarchySol_iff_exists_poly_residual` hold identically.

---

## 2. Sign in the Smooth Initial Condition $h(x)$ (Appendix Subsection 6.1)

- **Source location (`arXiv:2511.11137v1`)**: `final_version.tex`, Appendix Subsection 6.1,
  unnumbered display and accompanying description (lines 246–249).
- **Printed formula**: The smooth initial condition is printed as
  $$h(x) = \frac{1}{1 + e^{20(x - 0.5)}} + 0.7\left(\frac{1}{1 + e^{-20(x - 1)}} + \frac{1}{1 + e^{-20(x - 1.5)}}\right),$$
  and described immediately afterward as *"a smooth approximation of a discontinuous function equal
  to $1$ for $x < 0.5$, equal to $0.7$ for $1 < x < 1.5$, and $0$ elsewhere"* (used with right
  Dirichlet boundary condition $\psi(t, 2) = 0$ in the first three rows of the Appendix table).
- **Note**: Because both $(1 + e^{-\kappa(x - 1)})^{-1}$ and
  $(1 + e^{-\kappa(x - 1.5)})^{-1}$ are increasing logistic step-up functions approaching $1$ for
  $x > 1.5$, adding them instead of subtracting them causes the printed profile to exceed $0.7$ on
  all of $(1.5, \infty)$, evaluate to $> 1.39$ at $x = 2$ for $\kappa = 20$, and converge to
  $1.4 \neq 0$ as $\kappa \to +\infty$ for every $x > 1.5$
  (`printedKppInitialProfile_gt_seven_tenths_of_gt`, `erratum_printedKppInitialProfile20_at_two`,
  `erratum_tendsto_printedKppInitialProfile_right_tail`, and
  `erratum_printedKppInitialProfile_limit_ne_target` in `InitialProfiles.lean`).
- **Formalized statement**: Replacing `+` by `-` before the second logistic step-up term,
  $$h_\kappa(x) = \frac{1}{1 + e^{\kappa(x - 0.5)}} + 0.7\left(\frac{1}{1 + e^{-\kappa(x - 1)}} - \frac{1}{1 + e^{-\kappa(x - 1.5)}}\right)$$
  (`kppInitialProfile` and `kppInitialProfile20` in `InitialProfiles.lean`), yields a $C^\infty$
  profile satisfying $0 < h_\kappa(x) < 1$ for all $\kappa > 0$ and $x \in \mathbb{R}$,
  $h_{20}(2) < 10^{-3}$, and $\lim_{\kappa \to +\infty} h_\kappa(x) = \mathbf{1}_{(-\infty, 0.5)}(x)
  + 0.7\,\mathbf{1}_{(1, 1.5)}(x)$ at every continuity point $x \notin \{0.5, 1, 1.5\}$
  (`contDiff_kppInitialProfile`, `kppInitialProfile_pos`, `kppInitialProfile_lt_one`,
  `kppInitialProfile20_at_two_lt`, and `tendsto_kppInitialProfile_kppTargetStep`).

---

## 3. Off-by-One Summation Range in the Multi-Head Loss Average (Section 2.2, Equation (10))

- **Source location (`arXiv:2511.11137v1`)**: `final_version.tex`, Subsection 2.2, Equation (10)
  (line 146) together with lines 138 and 144.
- **Printed formula**: For a Multi-Head PINN with $K$ heads, the text states *"We compute a
  physics-informed loss for each head and average"* and displays
  $$\mathcal{L} = \frac{1}{K} \sum_{k=0}^{K} \mathcal{L}_k.$$
- **Note**: Summing from $k = 0$ through $K$ inclusive contains $K + 1$ terms
  rather than $K$ head losses. Whenever every head incurs an identical positive loss $c > 0$, the
  printed expression evaluates to $\frac{K + 1}{K} c > c$ rather than the average $c$
  (`printedMultiHeadAvg` and `erratum_printedMultiHeadAvg_const` in
  `GeneralPerturbativeTransfer.lean`).
- **Formalized statement**: Averaging over the $K$ heads indexed by `Fin K`
  ($\frac{1}{K} \sum_{k=0}^{K-1} \mathcal{L}_k$, or equivalently $\frac{1}{K} \sum_{k=1}^K
  \mathcal{L}_k$) in `multiHeadDirichletLoss` (`OneShotTransfer.lean`) gives a genuine $K$-head
  average that preserves any common head loss $c$ (`multiHeadDirichletLoss_eq_of_const_headLoss` in
  `GeneralPerturbativeTransfer.lean`).
