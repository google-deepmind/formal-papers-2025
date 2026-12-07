# Approximation of diffeomorphisms for quantum state transfers (`arXiv:2503.14450v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions, and
theorems in Eugenio Pozzoli and Alessandro Scagliotti, *Approximation of diffeomorphisms for
quantum state transfers* (`arXiv:2503.14450v3`, 2025).

## Formalization Notes

The notes below document generalizations, boundary examples, and manuscript-revision alignment
notes formalized in `Papers/arxiv_2503_14450/` alongside the statements in Eugenio Pozzoli and
Alessandro Scagliotti, *Approximation of diffeomorphisms for quantum state transfers*
(`arXiv:2503.14450v3`, `main.tex`).

### 1. Proposition 3.1 (Section 3, `main.tex`, lines 321–333): Control Subspace $\mathcal{U} = L^2$ and General Closed Subspaces

- **Source statement**: Proposition 3.1 assumes $\mathcal{U} = L^2([0, 1], \mathbb{R}^3)$ and
  $\psi_1 = (DP)^{1/2}(\psi_0 \circ P)$ for some $P \in \mathrm{Diff}^0(\mathbb{T})$, and proves
  that the worst-case optimal-control transfer error $\kappa(\alpha)$ satisfies
  $\lim_{\alpha \to 0} \kappa(\alpha) = 0$.
- **Formalized generalization and sharpness**: The Lean formalization proves both the exact
  $\mathcal{U} = L^2([0, 1], \mathbb{R}^3)$ result (`tendsto_kappaOptError_top_eq_zero`, generalized
  from the unit sphere $\mathcal{S}$ to arbitrary $\psi_0, \psi_1 \in L^2(\mathbb{T}, \mathbb{C})$)
  and the general closed-subspace asymptotic identity
  $$\lim_{\alpha \to 0^+} \kappa(\alpha) = \inf_{u \in \mathcal{U}} \min_{\theta \in [0, 2\pi)} \| |D\Phi_u^1|^{1/2}(\psi_0 \circ \Phi_u^1) - e^{i\theta}\psi_1 \|_{\mathcal{H}}^2$$
  for every closed subspace $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$
  (`tendsto_kappaOptError_nhdsGT_zero`). To illustrate why the $\mathcal{U} = L^2$ hypothesis in
  Proposition 3.1 cannot be dropped in general, `exists_closedSubspace_not_tendsto_kappaOptError_zero`
  exhibits the trivial closed subspace $\mathcal{U} = \{0\}$, $\psi_0 \equiv 1$, and
  $P(x) = x + \frac{1}{2}\sin x$, where $\kappa(\alpha)$ is a strictly positive constant
  independent of $\alpha > 0$.

### 2. Remark 2 (Section 3, `main.tex`, lines 349–362): Infimal Error for Non-Reachable Targets vs. Non-Orbit States

- **Source statement**: Remark 2 extends the asymptotic limit to cases where the target state
  $\psi_1 \in \mathcal{S}$ is not approximately reachable, or when $\mathcal{U} \neq L^2$, noting
  that the infimum on the right-hand side is strictly positive and provides a lower bound on the
  approximation error in that situation.
- **Formalized boundary example**: The unconditional limit identity (`tendsto_kappaOptError_nhdsGT_zero`)
  holds for all closed subspaces $\mathcal{U}$ and all $\psi_0, \psi_1 \in L^2(\mathbb{T}, \mathbb{C})$,
  with strict positivity if and only if $e^{i\theta}\psi_1$ stays outside the $L^2$-closure of the
  reachable orbit $\{ |D\Phi_u^1|^{1/2}(\psi_0 \circ \Phi_u^1) : u \in \mathcal{U} \}$ uniformly in
  $\theta \in [0, 2\pi)$. Complementing Remark 2,
  `exists_nonReachable_state_inf_phaseTransferErrHaar_eq_zero` shows that a target state such as
  $\psi_1 = \sqrt{2}\,\mathbf{1}_{(0, \pi)}$ need not lie in the exact $\mathrm{Diff}^0(\mathbb{T})$-orbit
  $\{ |DP|^{1/2}(\psi_0 \circ P) : P \in \mathrm{Diff}^0(\mathbb{T}) \}$ of $\psi_0 \equiv 1$
  (since $|DP| > 0$ everywhere), while still being approximately reachable by Moser's
  $L^2$-approximation theorem (Remark 1) and hence having infimal transfer error $0$ over
  $\mathcal{U} = L^2([0, 1], \mathbb{R}^3)$.

### 3. Section 4 (`main.tex`, lines 435–516) and Definition 1 (`main.tex`, lines 114–133): Revision Alignment

- **Numerical experiment constants**: `NumericalDiscretization.lean` aligns the named Section 4
  parameters with `arXiv:2503.14450v3` (`paperGridSteps := 961`, `paperStepSize := 2^(-6) / 15`,
  `paperLatticeSize := 628`, `paperAlpha := 10^(-7)`). Optimization in `main.tex` (line 482)
  uses Damped-BFGS with Wolfe line-search conditions (`paperStepEta := 125 / 1000000` and
  `paperStepEta_pos` from an earlier preprint revision are preserved for API continuity). As in
  the manuscript (`main.tex`, line 442, which writes $M = 961$ nodes $t_0, \dots, t_M$ with step
  size $2^{-6}/15$, whereas $960 \cdot 2^{-6}/15 = 1$), all discretization definitions and
  convergence theorems are parameterized over general $(M, h)$.
- **Time domain in Definition 1**: `IsTorusApproxReachable` (`Reachability.lean`),
  `IsTorusPhaseApproxReachable` (`PhaseReachability.lean`), and `IsRiemannianApproxReachable`
  (`SchrodingerSystem.lean`) quantify $\exists T \ge 0$, matching Definition 1 (`main.tex`, line 119:
  "there exist a time $T \geq 0$").

## Source & Attribution

- **Title**: *Approximation of diffeomorphisms for quantum state transfers*
- **Author(s)**: Eugenio Pozzoli, Alessandro Scagliotti
- **Copyright**: Copyright © 2025 Eugenio Pozzoli, Alessandro Scagliotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14450 (`arXiv:2503.14450v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations in `Papers/arxiv_2503_14450/` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms:

- **Mathematical coverage**: Every definition, proposition, theorem, and mathematical remark in
  Sections 1–4 of `main.tex` is formalized on canonical `Mathlib`,
  `TauCeti`, and `PaperLib` carriers (including the bilinear Schrödinger PDE on Riemannian
  manifolds and $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, Definition 1 reachability, Theorem 2.1,
  Moser's radial transport theorem in Remark 1, control-affine Carathéodory flows on $\mathbb{T}$,
  existence of minimizers for $\mathcal{J}^\alpha$ and $\mathcal{J}_N^\alpha$, Proposition 3.1,
  Remark 2, Remark 4 on at most countably many exceptional $\alpha$ in Eq. (3.3), Theorem 3.2 on
  $\Gamma$-convergence and strong $L^2$ pre-compactness, Section 4 explicit Euler discretization,
  Remark 6, and the benchmark wavefunctions $\psi_0, \psi_1', \psi_1''$).
- **Empirical experiments**: The Python/PyTorch Damped-BFGS runs and empirical convergence plots
  (`Fig. 1` and `Fig. 2`) are empirical numerical outputs and are not formalized; all mathematical
  equations, discretization schemes, parameter definitions, and benchmark states from Section 4 are
  formalized.
- **Generalizations and boundary examples**: Generalizations to arbitrary closed subspaces
  $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$ and boundary examples illustrating the
  sharpness of Proposition 3.1 and Remark 2 are documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2503_14450/`](Papers/arxiv_2503_14450/): 15 Lean 4 modules formalized inside
  `namespace Papers.arxiv_2503_14450`:
- [`CircleDiffeomorphisms.lean`](Papers/arxiv_2503_14450/CircleDiffeomorphisms.lean): circle carrier
  $\mathbb{T} = \mathrm{AddCircle}(2\pi)$, $\mathrm{Diff}^0(\mathbb{T})$ via degree-$1$ lifts,
  unitary half-density Koopman action $|DP|^{1/2}(\psi_0 \circ P)$ (`halfDensityHaarEquiv`,
  `halfDensityVolEquiv`), $C^1 \to L^2$ continuity, and Moser's theorem on $\mathbb{T}$ (Remark 1).
- [`VectorFieldFlows.lean`](Papers/arxiv_2503_14450/VectorFieldFlows.lean): skew-symmetric transport operator
  $\mathcal{T}_f$, global smooth autonomous circle flows $\Phi_f^t$, Liouville's Jacobian formula,
  method of characteristics PDE, and Lie-bracket generation of all Fourier modes from
  $\{\partial_x, \sin(x)\partial_x, \sin(2x)\partial_x\}$.
- [`SchrodingerSystem.lean`](Papers/arxiv_2503_14450/SchrodingerSystem.lean): $L^2$ unit sphere $\mathcal{S}$, weak
  distributional bilinear Schrödinger PDE on Riemannian manifolds, $d$-torus rotor potentials,
  unitary free Schrödinger group on $\mathbb{T}$, and exact interaction-picture Carathéodory
  propagator `torusSchrodingerPropagator`.
- [`WeakSolutions.lean`](Papers/arxiv_2503_14450/WeakSolutions.lean): equivalence between `torusSchrodingerPropagator`
  and weak distributional PDE solutions on $\mathbb{T}$.
- [`Reachability.lean`](Papers/arxiv_2503_14450/Reachability.lean): unitary Duhamel residual estimate, exact-phase
  small-time approximate reachability and transitivity, and the 4-mode Schrödinger system.
- [`PhaseReachability.lean`](Papers/arxiv_2503_14450/PhaseReachability.lean): phase-modulo approximate and small-time
  approximate reachability predicates (Definition 1), closure laws, and smooth-ansatz Duhamel
  estimates.
- [`GaugeTransportPulses.lean`](Papers/arxiv_2503_14450/GaugeTransportPulses.lean): three-pulse gauge-conjugation identity
  and small-time approximate reachability of half-density transport along finite products of
  controlled vector fields.
- [`FlowProductJet.lean`](Papers/arxiv_2503_14450/FlowProductJet.lean): joint $C^\infty$-smoothness of autonomous circle
  flows and discrete 1-jet Lie–Trotter and group-commutator flow product convergence.
- [`DiffeomorphismApproximationCore.lean`](Papers/arxiv_2503_14450/DiffeomorphismApproximationCore.lean): Lie subalgebra
  closure of autonomous flows in the $C^1$-closure of controlled-generator words, trigonometric
  polynomial $C^1$-density, and $C^1$ ODE stability.
- [`DiffeomorphismApproximation.lean`](Papers/arxiv_2503_14450/DiffeomorphismApproximation.lean): straight-line isotopy
  factorization and global $C^1$-density of controlled-generator flow words in
  $\mathrm{Diff}^0(\mathbb{T})$, yielding strong $L^2$ half-density approximation.
- [`ControlAffineFlow.lean`](Papers/arxiv_2503_14450/ControlAffineFlow.lean): Hilbert control space
  $L^2([0, 1], \mathbb{R}^3)$, control-affine Carathéodory ODE, spatial
  $C^\infty$-smoothness, Liouville Jacobian formula, and terminal flow $\Phi_u^1 \in
  \mathrm{Diff}^0(\mathbb{T})$.
- [`ControlAffineContinuity.lean`](Papers/arxiv_2503_14450/ControlAffineContinuity.lean): piecewise-constant realization
  of finite generator flow products and weak-$L^2$ to uniform-$C^1(\mathbb{T})$ (hence strong-$L^2$
  half-density) continuity of $u \mapsto \Phi_u^1$.
- [`EnsembleOptimalControl.lean`](Papers/arxiv_2503_14450/EnsembleOptimalControl.lean): Theorem 2.1,
  ensemble optimal control functional $\mathcal{J}^\alpha$, Direct Method existence of minimizers
  on closed subspaces $\mathcal{U}$, small-regularization asymptotics $\lim_{\alpha \to 0^+}
  \kappa(\alpha)$ (Remark 2 and Proposition 3.1), at-most-countability of exceptional
  regularization parameters (Remark 4 / Eq. (3.3)), and boundary examples.
- [`EnsembleGammaConvergence.lean`](Papers/arxiv_2503_14450/EnsembleGammaConvergence.lean): equispaced lattice empirical
  measure $\mu_N$, Riemann-sum weak-star convergence to Haar measure, discretized functional
  $\mathcal{J}_N^\alpha$, and Theorem 3.2 ($\Gamma$-convergence, strong $L^2$
  pre-compactness of minimizers, and convergence of minimum values).
- [`NumericalDiscretization.lean`](Papers/arxiv_2503_14450/NumericalDiscretization.lean): Section 4 piecewise-constant
  control subspace $\mathcal{U}^M$, explicit Euler discretization $F_u^1$ and convergence,
  Remark 6 ($\theta = 0$ phase minimum for $\mathbb{R}_{\ge 0}$-valued states), and $L^2$-normalized
  benchmark states $\psi_0, \psi_1', \psi_1''$.
