# MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs (`arXiv:2510.05885`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization target: Alexis Montoison, François Pacaud, Michael Saunders, Sungho Shin, and Dominique Orban, *MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs*, `arXiv:2510.05885` (<https://arxiv.org/abs/2510.05885>).

### 1. Omitted $(\Sigma_s + \hat{\rho}_k I)^{-1}$ Factor on the Right-Hand Side of Proposition 3.1 (Eq. $(K_{1s})$)

- **Source location**: `arxiv.tex`, Section 3.3, Proposition 3.1 (Eq. $(K_{1s})$, line 733) and the intermediate display in its proof (line 771).
- **Printed statement**: Eliminating $\Delta s = (\Sigma_s + \hat{\rho}_k I)^{-1}(\hat{\rho}_k J_{c_{\mathcal{I}}} \Delta t + r_s)$ from the first block row $K_t \Delta t - \hat{\rho}_k J_{c_{\mathcal{I}}}^\top \Delta s = r_t$ of $(K_1')$ is written with right-hand side
  $$r_t + \hat{\rho}_k J_{c_{\mathcal{I}}}^\top r_s$$
  in both the intermediate display (line 771) and Eq. $(K_{1s})$ (line 733).
- **Note**: Substituting $\Delta s = (\Sigma_s + \hat{\rho}_k I)^{-1}(\hat{\rho}_k J_{c_{\mathcal{I}}} \Delta t + r_s)$ into $K_t \Delta t - \hat{\rho}_k J_{c_{\mathcal{I}}}^\top \Delta s = r_t$ yields
  $$\bigl(K_t - \hat{\rho}_k^2 J_{c_{\mathcal{I}}}^\top (\Sigma_s + \hat{\rho}_k I)^{-1} J_{c_{\mathcal{I}}}\bigr)\Delta t = r_t + \hat{\rho}_k J_{c_{\mathcal{I}}}^\top (\Sigma_s + \hat{\rho}_k I)^{-1} r_s.$$
  The factor $(\Sigma_s + \hat{\rho}_k I)^{-1}$ multiplying $r_s$ is omitted in the printed right-hand side whenever $r_s \neq 0$ and $\Sigma_s + \hat{\rho}_k I \neq I$.
- **Counterexample & corrected formalization (`Papers/arxiv_2510_05885/KKTSystems.lean`)**:
  - `Papers.arxiv_2510_05885.proposition_3_1_printed_rhs_counterexample` constructs an explicit $n = 1$, $m_{\mathcal{E}} = 0$, $m_{\mathcal{I}} = 1$ instance with $W_t = 0$, $\Sigma_t = 0$, $J_{c_{\mathcal{I}}} = [1]$, $\hat{\rho}_k = 1 > 0$, $\Sigma_s = [1] \succ 0$, $r_t = [0]$, and $r_s = [2]$, for which the unique solution to $(K_1')$ is $(\Delta t, \Delta s) = (2, 2)$: the left-hand side of $(K_{1s})$ evaluates to $[1]$, matching $r_t + \hat{\rho}_k J_{c_{\mathcal{I}}}^\top (\Sigma_s + \hat{\rho}_k I)^{-1} r_s = [1]$, whereas the printed right-hand side $r_t + \hat{\rho}_k J_{c_{\mathcal{I}}}^\top r_s$ equals $[2] \neq [1]$.
  - `Papers.arxiv_2510_05885.k1PrimeSystem_iff_k1sSystem` formalizes Proposition 3.1 with the corrected right-hand side $r_t + \hat{\rho}_k J_{c_{\mathcal{I}}}^\top (\Sigma_s + \hat{\rho}_k I)^{-1} r_s$.

## Source & Attribution

- **Title**: *MadNCL: A GPU Implementation of Algorithm NCL for Large-Scale, Degenerate Nonlinear Programs*
- **Author(s)**: Alexis Montoison, François Pacaud, Michael Saunders, Sungho Shin, Dominique Orban
- **Copyright**: Copyright © 2025 Alexis Montoison, François Pacaud, Michael Saunders, Sungho Shin, Dominique Orban (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05885 (`arXiv:2510.05885v1`, October 2025; arXiv `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, optimality equivalences, constraint qualification properties, KKT linear-system reductions, block $LDL^\top$ decompositions, and matrix inertia theorems of `arXiv:2510.05885` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Subproblem formulations & constraint qualifications (`Section 1`, `Section 2.2`, `Section 3.1`)**: global and local minimizer equivalences between the bound-constrained ($\mathrm{BC}_k$) and nonlinearly constrained ($\mathrm{NC}_k$) augmented Lagrangian subproblems, unconditional full row rank of $\begin{bmatrix} J & I \end{bmatrix}$, and unconditional LICQ/MFCQ for $\mathrm{NC}_k$ under strict variable bounds $\ell_i < u_i$ (with sharpness when $\ell_{i_0} = u_{i_0}$).
- **NCL optimality, Algorithm 1 (`MadNCL`), & barrier homotopy (`Section 2`)**: the NCL Lagrangian, five-block KKT conditions and exact recovery of original NLP KKT points at $r = 0$, the outer-loop multiplier/penalty update rule, the inner IPM homotopy barrier system, and the Algorithm 1 extrapolation acceptance test and geometric/superlinear parameter updates.
- **KKT linear-system reductions & block $LDL^\top$ factorizations (`Section 3.1–3.3`)**: the NCO-to-NLP slack reformulation, equivalence between the 5-block Newton system $(K_3)$ and the symmetrized system $(K_2)$, permuted block $LDL^\top$ factorizations of $(K_2)$ and $(K_{2r})$, exact linear-system equivalences $(K_2) \leftrightarrow (K_{2r}) \leftrightarrow (K_1)$, and Proposition 3.1 eliminating slack steps from $(K_1')$ to $(K_{1s})$ (with the corrected $(\Sigma_s + \hat{\rho}_k I)^{-1}$ factor on $r_s$; see `## Formalization Notes`) together with the asymptotic limits $(\Omega_k)_{jj} \to 1$ and $(\Omega_k)_{jj} \to 0$.
- **Matrix inertia, SQD strong factorizability, & regularization (`Section 3.1–3.4`)**: three-part matrix inertia, Haynsworth inertia additivity, Vanderbei's symmetric quasi-definite (SQD) strong $LDL^\top$ factorizability for every symmetric permutation, Gould's (1985) saddle-point inertia characterization, Sylvester inertia equivalences across $(K_2)$, $(K_{2r})$, $(K_1)$, and $(K_{1s})$ (Proposition 3.2), and existence of sufficiently large primal regularization $\delta_0 > 0$.
- **Gradient scaling & MPCC degeneracy (`Section 4.2`, `Section 5.3`)**: invariance of feasibility, global/local minimizers, KKT points (with explicit multiplier rescaling), MFCQ, and LICQ under automatic gradient scaling, and universal failure of both MFCQ and LICQ at every feasible point of equality- and inequality-formulated MPCCs.

Empirical CPU/GPU solver benchmarks and performance profiles on CUTEst, PGLIB OPF, COPS, and SCOPF test suites (`Section 4.1`, `Section 4.3–4.4`, `Section 5.1–5.3`) are numerical experiments rather than mathematical theorems and are out of scope.

## Module Map

- `Papers/arxiv_2510_05885.lean` — Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2510_05885/Formulation.lean` — NLP, $\mathrm{BC}_k$, and $\mathrm{NC}_k$ subproblem equivalences, full row rank and unconditional LICQ/MFCQ for $\mathrm{NC}_k$, automatic gradient scaling invariance, and universal MFCQ/LICQ failure for MPCCs.
- `Papers/arxiv_2510_05885/SaddleInertia.lean` — Three-part matrix inertia, Haynsworth inertia additivity, Vanderbei SQD strong factorizability, Gould's saddle-point inertia theorem, Sylvester inertia equivalences across $K_2$, $K_{2r}$, $K_1$, and $K_{1s}$ (Proposition 3.2), and primal regularization existence.
- `Papers/arxiv_2510_05885/KKTSystems.lean` — NCL Lagrangian and KKT optimality conditions, outer-loop updates, inner IPM homotopy barrier system and Algorithm 1 updates, NCO-to-NLP reformulation, and the KKT reduction chain $K_3 \leftrightarrow K_2 \leftrightarrow K_{2r} \leftrightarrow K_1 \leftrightarrow K_{1s}$ (Proposition 3.1).
- `## Formalization Notes` — Statement discrepancy note and compiling counterexample for Proposition 3.1 (Eq. $(K_{1s})$).
