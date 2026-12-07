# On the dynamical evolution of randomness Part A: Random experiments as dynamical systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical analyses and dynamical stability results from
Allen Lobo and Saravanan Arumugam, *On the dynamical evolution of randomness Part A: Random
experiments as dynamical systems* (`arXiv:2502.13978v2`).

## Source & Attribution

- **Title**: *On the dynamical evolution of randomness Part A: Random experiments as dynamical systems*
- **Author(s)**: Allen Lobo, Saravanan Arumugam
- **Copyright**: Copyright © 2025 Allen Lobo, Saravanan Arumugam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.13978 (`arXiv:2502.13978v2`); arXiv physics.data-an (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

- **Section 2 (Mathematical Analyses)**: Formalized in full (`Defs.lean` and `Evolution.lean`),
  including empirical probabilities $P_i^\varepsilon = f_i / n$, $\Lambda$-entropy
  $\Lambda_\sigma = \prod_{i=1}^m P_i^\varepsilon$, theoretical $\Lambda_\sigma^0 = \prod_{i=1}^m P_i$,
  the empirical randomness parameter $\sigma_\epsilon = |\Lambda_\sigma - \Lambda_\sigma^0|$ and sign
  decomposition $\Lambda_\sigma = \Lambda_\sigma^0 + \delta \sigma_\epsilon$, small-sample pigeonhole
  vanishing for $n < m$, the AM-GM upper bound $\Lambda_\sigma \le (1/m)^m$ with equality iff
  $f_i = n/m$, continuous-trial differential identities for $\Lambda_\sigma$ and $\prod_i f_i$,
  individual and pairwise frequency ODEs (for general $m$ and $m = 2$), the integral representation
  of $f_j(n) - f_j(n_0)$ on $[n_0, n]$ ($n_0 > 0$, avoiding the $n = 0$ singularity), and almost-sure
  convergence $\Lambda_\sigma \to \Lambda_\sigma^0$ and $\sigma_\epsilon \to 0$ via the Strong Law
  of Large Numbers.
- **Section 3 (Numerical Simulation and Experimental Verification)**: Consists of MATLAB pseudo-random
  coin-toss and dice-roll simulations and IBM Quantum single-qubit Hadamard circuit experiments
  rather than formal mathematical theorems, and is therefore outside the theorem-proving scope.
- **Section 4 (Dynamical Behaviour and Stability Analysis)**: Formalized in full (`Stability.lean`),
  including the reduction of the two-outcome Malthusian $\Lambda$-entropy growth law to the nonlinear
  ODE $\frac{dP_H}{dn} = h(f,n) P_H \frac{1 - P_H}{1 - 2P_H}$ away from $P_H = 1/2$, equilibrium
  classification ($P_H^* \in \{0, 1\}$ for $h \neq 0$, and constant $\Lambda_\sigma$ when $h = 0$),
  the Jacobian derivative $h \frac{1 + 2P_H^2 - 2P_H}{(1 - 2P_H)^2}$ evaluating to $h$ at both
  equilibria $P_H^* = 0$ and $P_H^* = 1$, and the sign/flow analysis on $(0, 1/2)$ and $(1/2, 1)$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2502_13978.lean` | Root umbrella importing all paper modules |
| `Papers/arxiv_2502_13978/Defs.lean` | Core definitions (`empiricalProb`, `lambdaEntropy`, `theoreticalLambdaEntropy`, `empiricalRandomnessParam`, `lambdaEntropySign`, `malthusianGrowthRate`, `twoOutcomeProbVectorField`), pigeonhole vanishing, and AM-GM bounds |
| `Papers/arxiv_2502_13978/Evolution.lean` | Logarithmic derivatives, frequency-product evolution via `σ_ε`, individual and pairwise frequency ODEs, integral representation, and SLLN convergence |
| `Papers/arxiv_2502_13978/Stability.lean` | Two-outcome nonlinear probability ODE, equilibrium points, Jacobian derivative at `0` and `1`, and phase-flow sign analysis |
