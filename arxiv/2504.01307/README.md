# A novel semi-analytical multiple invariants-preserving integrator for conservative PDEs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, and theorems in Wei Shi, Bin Wang, and Kai Liu, *A novel semi-analytical multiple invariants-preserving integrator for conservative PDEs* (`arXiv:2504.01307`, `semi-anlytical.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three statement discrepancies were identified while formalizing `arXiv:2504.01307` (`semi-anlytical.tex`). Each item is accompanied by a compiling counterexample and an amended formulation in the Lean modules.

### 1. Time-Symmetry of the One-Endpoint Projection Integrator (Section 3, Remark 3.3, lines 290–291)

- **Source statement**: Remark 3.3 (`semi-anlytical.tex`, lines 290–291) asserts that if both the discrete variational derivatives $\frac{\delta \mathcal{H}_i}{\delta(u^{k+1}, u^k)}$ ($i = 1, \dots, n$) and the underlying integrator $\psi_h$ are symmetric, then the projection integrator
  $$u^{k+1}(x) = u^k(x) + \mathcal{P}(u^{k+1}(x), u^k(x))\bigl(\psi_h(u^k(x)) - u^k(x)\bigr)$$
  (Eqs. (12)–(13)) is symmetric as well.
- **Note**: While $\mathcal{P}(u^{k+1}, u^k) = \mathcal{P}(u^k, u^{k+1})$ when each discrete variational derivative is symmetric, the predictor increment $\psi_h(u^k) - u^k$ evaluates $\psi_h$ only at the left endpoint $u^k$. Swapping $(u^k, u^{k+1}, h) \mapsto (u^{k+1}, u^k, -h)$ leaves a generally nonzero residual
  $$\mathcal{P}(u^{k+1}, u^k)\bigl(\psi_h(u^k) + \psi_{-h}(u^{k+1}) - (u^k + u^{k+1})\bigr)$$
  (`Papers.arxiv_2504_01307.isProjectionStep_rev_iff` in `ProjectionIntegrator.lean`).
- **Counterexample and formalization**: On `SmoothPeriodic Real.pi` for the conservative periodic transport equation $u_t = \partial_x u$ with quadratic energy $\mathcal{H}_1[u] = \frac{1}{2}\|u\|^2$, symmetric AVF discrete variational derivative $\frac{1}{2}(u + v)$, and time-symmetric second-order flow $(\psi_h u)(x) = \exp(h^3) u(x + h)$, the initial profile $u_0(x) = \cos x$ at $h = \pi / 2$ admits a unique forward projection step `transportForwardCosStep` (`existsUnique_isProjectionStep_expTransportFlow`), whereas the reverse step with $-h = -\pi / 2$ does not return to $u_0$ (`not_isProjectionStep_expTransportFlow_rev`). Time-symmetry holds unconditionally when $\psi_h$ already preserves all $\mathcal{H}_i$ (`isProjectionStep_rev_of_invariants_eq`) or when $\psi_h(u^k) - u^k$ is replaced by a skew-symmetric two-point increment such as $\frac{1}{2}((\psi_h(u^k) - u^k) + (u^{k+1} - \psi_{-h}(u^{k+1})))$ (`isTwoPointProjectionStep_symmetrizedIncrement_symm_iff`).

### 2. Extraneous Step-Size Factor $h$ in the KdV Projection Formula (Section 4.1, Eq. (29), line 492)

- **Source statement**: Eq. (29) (`semi-anlytical.tex`, line 492) writes the concrete KdV projection Runge–Kutta integrator as
  $$u^{k+1}(x) = u^k(x) + h\mathcal{P}(u^{k+1}(x), u^k(x))\bigl(\psi_h(u^k(x)) - u^k(x)\bigr),$$
  with an explicit factor $h$ multiplying $\mathcal{P}(u^{k+1}(x), u^k(x))(\psi_h(u^k(x)) - u^k(x))$.
- **Note**: In Section 3, Eqs. (12)–(13) (lines 278–282) write $u^{k+1} = u^k + \mathcal{P}(u^{k+1}, u^k)(\psi_h(u^k) - u^k)$ without an extra $h$ because the one-step predictor increment $\psi_h(u^k) - u^k = h \sum_{i=1}^s b_i f(U^{k,i})$ (Definitions 3.2–3.3, lines 298 and 321) already carries the factor $h$. Multiplying $\psi_h(u^k) - u^k$ by an additional factor $h$ scales the time increment to $O(h^2)$, preserving the three invariants (`IsPrintedKdVProjectionStep.invariants_eq`) while violating consistency as $h \to 0$.
- **Counterexample and formalization**: On `SmoothPeriodic Real.pi` with $\alpha = 0$ and $\nu = -1$ (valid standing parameters in Eq. (19), line 415), exact periodic KdV wave `cosKdVWave t x = cos(x + t)`, and exact one-step shift flow `transportShift h` (which has zero local truncation error, hence order $p$ for every $p \ge 1$), the printed Eq. (29) local defect equals $(1 - h)(\cos(\cdot + h) - \cos(\cdot))$ (`printedKdVProjectionDefect_cosKdVWave_zero`) and fails even first-order consistency $O(h^2)$ (`not_printedKdVProjectionDefect_cosKdVWave_isBigO_sq` in `KdVProjectionRK.lean`). Omitting the extra factor $h$ recovers `IsKdVProjectionStep`, which preserves mass, momentum, and energy (`IsKdVProjectionStep.invariants_eq`) and inherits order-$p$ accuracy (`kdvProjectionLocalDefect_isBigO_pow_along_classicalKdV`).

### 3. Extraneous Coefficient $\alpha$ in the Coordinate-Space Projection Equations (Section 4.2, Eqs. (34) and (37), lines 588 and 623)

- **Source statement**: Eqs. (34) and (37) (`semi-anlytical.tex`, lines 588 and 623) write the predictor coordinate difference as
  $$\alpha \int_{-l}^l \boldsymbol{\omega}(x)\psi_h(\boldsymbol{\omega}(x)^\top \boldsymbol{u}^k)\,dx - \boldsymbol{u}^k \quad\text{and}\quad \alpha \int_{-l}^l \boldsymbol{\omega}_{2N+1}(x)\psi_h(\boldsymbol{\omega}_{2N+1}(x)^\top \boldsymbol{u}^k_{2N+1})\,dx - \boldsymbol{u}^k_{2N+1}.$$
- **Note**: Projecting $\psi_h(\boldsymbol{\omega}_{2N+1}(x)^\top \boldsymbol{u}^k_{2N+1}) - \boldsymbol{\omega}_{2N+1}(x)^\top \boldsymbol{u}^k_{2N+1}$ onto $\mathcal{V}_N = \mathrm{span}\{\omega_0, \dots, \omega_{2N}\}$ using the orthonormality $\int_{-l}^l \boldsymbol{\omega}_{2N+1}(x)\boldsymbol{\omega}_{2N+1}(x)^\top\,dx = I_{2N+1}$ yields $\int_{-l}^l \boldsymbol{\omega}_{2N+1}(x)\psi_h(\boldsymbol{\omega}_{2N+1}(x)^\top \boldsymbol{u}^k_{2N+1})\,dx - \boldsymbol{u}^k_{2N+1}$ with coefficient $1$ rather than the PDE nonlinearity parameter $\alpha$. Because $(I_{2N+1} - P_{2N+1})w$ remains orthogonal to the columns of $G_{2N+1}$ for every vector $w$, Theorem 4.1 still holds for the printed Eq. (37) (`IsPrintedTruncatedProjectionStep.invariants_eq`), but for $\alpha \ne 1$ (such as $\alpha = -1$ in Problem 4.1) the predictor difference fails to vanish when $\psi_h = \mathrm{id}$.
- **Counterexample and formalization**: At $\psi_h = \mathrm{id}$, the exact coordinate predictor `spectralAnalysis l N (id (spectralSynthesis l N c)) - c` vanishes identically (`exactTruncatedPredictor_id`), whereas the printed Eq. (37) predictor equals $(\alpha - 1) \cdot \boldsymbol{c}$ (`printedTruncatedPredictor_id`) and is nonzero whenever $\alpha \ne 1$ and $\boldsymbol{c} \ne 0$, in particular giving $-2\boldsymbol{c} \ne 0$ for $\alpha = -1$ (`printedTruncatedPredictor_id_problem41_ne_zero` in `SpectralFullDiscretization.lean`).

## Source & Attribution

- **Title**: *A novel semi-analytical multiple invariants-preserving integrator for conservative PDEs*
- **Author(s)**: Wei Shi, Bin Wang, Kai Liu
- **Copyright**: Copyright © 2025 Wei Shi, Bin Wang, Kai Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01307 (`arXiv:2504.01307v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, propositions, lemmas, and theorems in Sections 2–4 of `arXiv:2504.01307` under standard Lean axioms:

- **Section 2**: Smooth `2l`-periodic profile space `SmoothPeriodic l` equipped with its `L²([-l, l])` inner product and isometric embedding into `Lp ℝ 2 (volume.restrict (Set.Ioc (-l) l))`, skew-adjoint spatial differentiation `∂_x`, alternating integration by parts, directional and Euler–Lagrange variational derivatives, continuous energy conservation along Hamiltonian trajectories, discrete variational derivatives (Definition 2.1), divided-difference/quotient discrete variational derivatives, and average-vector-field (AVF) discrete variational derivatives.
- **Section 3**: Semi-analytical discrete variational derivative integrators (including quotient, AVF, and state-dependent midpoint skew-adjoint variants) with single-step and multi-step energy preservation; joint invariant level sets `M`, continuous and discrete tangent spaces `T_{(v, w)} M` (Definition 3.1), discrete-tangent multi-invariant conservation (Lemma 3.1), continuous orthogonal projection `discreteTangentProj` onto `T_{(v, w)} M` (Remark 3.2), general projection and `s`-stage projection Runge–Kutta integrators (Definitions 3.2–3.3), preservation of `p`-th order local accuracy (Theorem 3.1), and a complete time-symmetry characterization with a counterexample and symmetric two-point repair (Remark 3.3).
- **Section 4.1**: Periodic Korteweg–de Vries equation `u_t = α u u_x + ν u_{xxx}`, Hamiltonian formulation, quotient and AVF DVD integrators for KdV, mass, momentum, and energy functionals with their AVF discrete variational derivatives, simultaneous conservation of all three invariants for the concrete KdV projection and projection Runge–Kutta integrators, classical 4-stage 4th-order Runge–Kutta Butcher tableau and order conditions, and Hirota's exact two-soliton solution (Problem 4.1).
- **Section 4.2**: `L²([-l, l])`-orthonormal trigonometric Fourier basis `ω_m`, Parseval identity and isometric embedding into `ℓ²(ℕ)`, pointwise Fourier expansion, skew-symmetric differentiation matrix `D_{2N+1}` and iterated derivative law `ω^{(k)} = D^k ω`, `(2N+1)`-mode spectral synthesis and analysis, the `(2N+1) × 3` discrete gradient matrix `G_{2N+1}` and orthogonal projection matrix `P_{2N+1} = G_{2N+1} (G_{2N+1}ᵀ G_{2N+1})⁻¹ G_{2N+1}ᵀ`, simultaneous exact conservation of truncated mass `M_{2N+1}`, truncated momentum `K_{2N+1}`, and truncated energy `H_{2N+1}` (Theorem 4.1), and a rank-3 Gram invertibility witness on the Problem 4.1 parameters (`α = -1`, `ν = -1`, `l = 40`).

Empirical numerical simulation plots in Figure 1 are not formalized, while all underlying analytical formulas, Butcher tableaux, and discrete conservation laws are formalized. Three minor statement discrepancies in `arXiv:2504.01307` are documented with verified counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2504_01307.lean](Papers/arxiv_2504_01307/): Root umbrella exporting all formalization modules.
- [DiscreteVariationalDerivative.lean](Papers/arxiv_2504_01307/DiscreteVariationalDerivative.lean): Function space `SmoothPeriodic l`, variational derivatives, discrete variational derivatives, and single-invariant semi-analytical DVD integrators.
- [ProjectionIntegrator.lean](Papers/arxiv_2504_01307/ProjectionIntegrator.lean): Multi-invariant level sets, discrete tangent spaces, continuous orthogonal projection `discreteTangentProj`, projection and projection Runge–Kutta integrators, order-`p` accuracy preservation, and time-symmetry analysis.
- [KdVSemiAnalytical.lean](Papers/arxiv_2504_01307/KdVSemiAnalytical.lean): Periodic KdV Hamiltonian formulation, quotient and AVF DVD integrators, mass/momentum/energy invariants, classical 4th-order Runge–Kutta tableau, and Hirota two-soliton solution.
- [FourierSpectralBasis.lean](Papers/arxiv_2504_01307/FourierSpectralBasis.lean): Trigonometric orthonormal basis on `[-l, l]`, Parseval/pointwise expansion, skew-symmetric differentiation matrix `D_{2N+1}`, and `(2N+1)`-mode spectral synthesis/analysis.
- [KdVProjectionRK.lean](Papers/arxiv_2504_01307/KdVProjectionRK.lean): Concrete 3-generator discrete gradient span, multi-invariant KdV projection RK integrator, conservation laws, order-`p` accuracy, and analysis of Eq. (29).
- [SpectralFullDiscretization.lean](Papers/arxiv_2504_01307/SpectralFullDiscretization.lean): Truncated KdV invariants, projection matrix `P_{2N+1}`, Theorem 4.1 truncated invariant preservation, analysis of Eqs. (34) and (37), and Problem 4.1 rank-3 witness.
- `## Formalization Notes`: Formalization notes on statement discrepancies in `arXiv:2504.01307`.
