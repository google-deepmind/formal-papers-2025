# Positive Singular Solutions of a Certain Elliptic PDE (`arXiv:2503.09818`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Negar Mohammadnejad, *"Positive singular solutions of a certain elliptic PDE"* (`arXiv:2503.09818`).

## Formalization Notes

- **Author**: Negar Mohammadnejad
- **Source**: `arXiv:2503.09818v3` (`https://arxiv.org/abs/2503.09818`), DOI: `https://doi.org/10.1016/j.jmaa.2025.130033`

None.

## Source & Attribution

- **Title**: *Positive singular solutions of a certain elliptic PDE*
- **Author(s)**: Negar Mohammadnejad
- **Copyright**: Copyright © 2026 Negar Mohammadnejad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09818 (`arXiv:2503.09818`); DOI: https://doi.org/10.1016/j.jmaa.2025.130033; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, intermediate ODE and PDE estimates, linear theory, and nonlinear fixed-point existence theory of `arXiv:2503.09818` inside `namespace Papers.arxiv_2503_09818`, exported via `Papers/arxiv_2503_09818.lean`:

- **Nonlinear elliptic system (Theorem 1.1)**: for dimension $N \ge 3$, gradient power $\frac{N}{N - 1} < p < 2$, and nonnegative continuous functions $\kappa_1, \kappa_2$ on $\mathbb{R}^N$ (and more generally on $\overline{B_1}$) satisfying $\kappa_1(0) = \kappa_2(0) = 0$, there exists an infinite one-parameter family $(u_t, v_t)$ ($t \ge T > 1$) of strictly positive singular weak solutions to
  $$-\Delta u = (1 + \kappa_1(x)) |\nabla v|^p, \qquad -\Delta v = (1 + \kappa_2(x)) |\nabla u|^p \quad \text{in } B_1 \setminus \{0\}, \qquad u = v = 0 \quad \text{on } \partial B_1$$
  that blow up to $+\infty$ as $x \to 0$ ($x \ne 0$) and converge uniformly to $0$ on $\{x \in \mathbb{R}^N : \varepsilon \le \|x\| \le 1\}$ as $t \to +\infty$ for every $\varepsilon > 0$ (`exists_infinite_positive_singular_solutions`, `exists_positive_singular_solution_family_closedBall`, `infinite_setOf_positive_singular_solutions`).
- **Explicit radial singular model (Example 1.2 & Section 3.2)**: explicit profile $w_t(r) = \int_r^1 (t y^\xi + \beta y)^{-1/(p-1)} \, dy$ solving $-\Delta w_t = |\nabla w_t|^p$ in $B_1 \setminus \{0\}$ with $w_t = 0$ on $\partial B_1$, its origin asymptotics $\lim_{r \to 0^+} r^{\sigma + 1} w_t'(r) = -C_\beta$ and $\lim_{r \to 0^+} r^\sigma w_t(r) = C_\beta / \sigma$, uniform decay away from the origin as $t \to \infty$, and annular harmonic barrier positivity for weak superharmonic functions.
- **Linearized scalar and coupled theory (Section 2)**: weighted Banach spaces $X$ (`WeightedC1ZeroSpace`) and $Y$ (`WeightedC0Space`), closed zero-spherical-mean subspaces $X_1$ and $Y_1$, kernel uniqueness for $L_0^\pm$ (Lemma 2.3) and $L_t^\pm$ across $0 < R \le \infty$ and $0 \le t \le \infty$ (Lemma 2.4), shell $C^{1, 1/2}$ regularity and compactness, uniform zero-mean a priori estimates (Theorem 2.5), Banach parameter continuation in $t \ge 0$ (Corollary 2.6), radial $k = 0$ integrating-factor solvers and $t = 0$ Euler mode solvers (Lemmas 2.7, 2.8, and 2.9), full-space bounded linear right-inverses for $L_t^\pm$ (Proposition 2.2), and the coupled linearized system solver (Proposition 2.1).
- **Nonlinear contraction estimates (Section 3)**: norm-power vector inequalities for $1 < p \le 2$ (Lemma 3.1), weighted $C^0$ ball-mapping and Lipschitz difference bounds on the nonlinear forcing and fixed-point map $T_t$ over $\mathcal{F}_R$ (Lemma 3.2, Lemma 3.3, and Claims 1–4), and a concrete three-dimensional anisotropic witness (`nonvacuity_witness_dim3`).

All declarations in `Papers.arxiv_2503_09818` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses.

## Module Map

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| `Defs.lean` | Scaling exponents (`xiParam`, `betaParam`, `sigmaParam`, `cBetaParam`), punctured domains, `radialModel`, weak/classical PDE predicates | Section 1, Example 1.2, Remark 1.3 |
| `FunctionSpaces.lean` | Weighted Banach spaces $Y$, $X$, product $X \times X$, closed ball $\mathcal{F}_R$, zero-mean subspaces $Y_1$, $X_1$, spherical-mean decomposition, radial integration bound | Sections 2.1, 2.4 |
| `RadialModel.lean` | Explicit radial singular solution $w_t$, linearized decoupling into $L_t^\pm$, origin and large-$t$ asymptotics, weak superharmonic positivity | Example 1.2, Sections 1.1, 3.2, 3.4 |
| `PolarHarmonicModes.lean` | Polar spherical harmonic mode embedding and spherical-mean projection bounds | Section 2.1 |
| `SphericalModeODE.lean` | Radial mode ODE derivation for weak solutions of $L_t^\pm$ against spherical harmonics | Sections 2.1–2.3 |
| `LinearKernel.lean` | Phragmén–Lindelöf and integrating-factor kernel uniqueness for $L_0^\pm$ and $L_t^\pm$ | Lemmas 2.3, 2.4 |
| `RadialModesCore.lean` | Shared radial integrating factors, transition radius, and radial mode ODE identities | Lemmas 2.7, 2.9 |
| `RadialZeroModePos.lean` | $t$-uniform radial ($k = 0$) ODE estimates and right-inverse `radialZeroSolverPos` for $L_t^+$ | Lemma 2.7 |
| `RadialZeroModeSolvers.lean` | $t$-uniform radial ($k = 0$) ODE estimates and right-inverse `radialZeroSolverNeg` for $L_t^-$ | Lemma 2.9 |
| `RadialModes.lean` | Variation-of-parameters Euler mode solver at $t = 0$ for all spherical harmonic degrees $k \ge 0$ | Lemma 2.8 |
| `ZeroMeanApprox.lean` | Dense finite-mode zero-mean approximation and exact $t = 0$ solvability on $Y_1$ | Section 2.4 |
| `BallHolderRegularity.lean` | Global and annular Calderón–Zygmund $W^{2, q}$ to $C^{1, 1/2}$ regularity on balls and shells | Section 2.4 |
| `ShellCompactness.lean` | Arzelà–Ascoli $C^{1, 1/2}$ compactness on unit-ball boundary shells and dyadic annuli | Section 2.4 |
| `PuncturedShellCompactness.lean` | Diagonal local $C^1$ compactness and weak PDE limit passage on $B_1 \setminus \{0\}$ and $\mathbb{R}^N \setminus \{0\}$ | Section 2.4 |
| `AprioriEstimates.lean` | Uniform $t$-independent weighted $C^1$ a priori estimate for $L_t^\pm$ on $X_1$ | Theorem 2.5 |
| `DriftPerturbation.lean` | Bounded linear drift-difference operators `ltDriftDiffC0` and `ltDriftDiffZeroMean` | Section 2.4 |
| `LinearTheory.lean` | $t = 0$ solvability and Banach continuation on $X_1$, full-space solvers `ltSolverPos`/`ltSolverNeg`, coupled solver `linearSystemSolver` | Corollary 2.6, Propositions 2.1, 2.2 |
| `PowerInequalities.lean` | Norm-power Taylor remainder and difference inequalities for $1 < p \le 2$ | Lemma 3.1 |
| `NonlinearForcing.lean` | Bundled nonlinear forcing maps, weighted ball and Lipschitz bounds, fixed-point PDE bridge | Lemmas 3.2, 3.3, Claims 1–4 |
| `MainTheorem.lean` | Operator $T_t$, coupled ball-mapping and contraction lemmas, Theorem 1.1, `Set.Infinite` family, 3D non-vacuity witness | Lemmas 3.2, 3.3, Theorem 1.1 |
