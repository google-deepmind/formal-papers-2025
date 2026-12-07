# Formalization of *Central-Upwind Scheme for the Phase-Transition Traffic Flow Model* (`arXiv:2504.12153`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `CKMZ_PTM_Revised.tex` (`arXiv:2504.12153v2`, dated 2025-06-30; Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng, *Central-Upwind Scheme for the Phase-Transition Traffic Flow Model*).

### 1. Boundary-Case Strict Inequality Gap in Phase-Space Projection (`\label{appc}`, Section 3.1, lines 506–514)

#### Source Statement
In Section 3.1 (`\label{appc}`, *Projection onto $L_f$ or $\Omega_c$*, lines 498–517), the paper states that any pair $(\widetilde{\rho}, \widetilde{q})$ lying neither on $L_f$ nor in $\Omega_c$ is projected onto $L_f$ or $\Omega_c$ via four mutually exclusive cases:

- **Case I:** $\widetilde{\rho} \le \rho^f_{\mathrm{cr}}$;
- **Case II:** $\rho^f_{\mathrm{cr}} < \widetilde{\rho} < \rho^c_{\mathrm{cr}}$ and $\widetilde{q} > L_3(\widetilde{\rho})$;
- **Case III:** $\rho^c_{\mathrm{cr}} < \widetilde{\rho}$ and $\widetilde{q} > L_1(\widetilde{\rho})$;
- **Case IV:** $\rho^f_{\mathrm{cr}} < \widetilde{\rho}$ and $\widetilde{q} < L_2(\widetilde{\rho})$.

#### Note
Both Case II ($\widetilde{\rho} < \rho^c_{\mathrm{cr}}$) and Case III ($\rho^c_{\mathrm{cr}} < \widetilde{\rho}$) use strict inequalities at the critical intersection density $\rho^c_{\mathrm{cr}}$ where $L_1(\rho^c_{\mathrm{cr}}) = L_3(\rho^c_{\mathrm{cr}})$. Consequently, for any admissible model parameters (including Table 1's `table1Params`), the state
$$(\widetilde{\rho}, \widetilde{q}) = \bigl(\rho^c_{\mathrm{cr}},\, L_1(\rho^c_{\mathrm{cr}}) + 1\bigr)$$
satisfies $\widetilde{\rho} \in (0, \rho_{\max})$ and lies strictly outside $L_f \cup \Omega_c$, yet matches none of Cases I–IV in the literal algorithm (`projectStateRaw`), so the literal rule leaves it unchanged outside $L_f \cup \Omega_c$.

#### Lean Counterexample and Amended Theorem
Implemented in `Papers/arxiv_2504_12153/Projection.lean`:

- Counterexample (general admissible parameters and concrete Table 1 witness):
  - `PhaseTransitionTraffic.not_mem_union_projectStateRaw_at_rhoCrC`
  - `PhaseTransitionTraffic.table1_projectStateRaw_counterexample`
- Repair: closing Case III to the non-strict condition $\rho^c_{\mathrm{cr}} \le \widetilde{\rho}$ (`PhaseTransitionTraffic.projectState`) agrees with `projectStateRaw` everywhere except on the half-line $\{\rho^c_{\mathrm{cr}}\} \times (L_1(\rho^c_{\mathrm{cr}}), \infty)$ (`projectState_eq_projectStateRaw_of_ne`), preserves $\widetilde{\rho}$ (`projectState_fst`), maps every state with $\widetilde{\rho} \in [0, \rho_{\max}]$ into $L_f \cup \Omega_c$ (`projectState_mem_union`), fixes $L_f \cup \Omega_c$ (`projectState_eq_of_mem_union`), and is idempotent (`projectState_idempotent`).

---

### Routine Precision and Notation Notes

The items below are not mathematical discrepancies in the paper's theorems, but are recorded transparently for readers comparing the Lean formalization against the TeX source:

1. **Appendix B eigenvector scaling at equilibrium $q = q^*$ (`\label{appb}`, lines 1081–1097):** The first column of $R_{j+1/2}$ in Appendix B uses $\widehat{\rho}_{j+1/2} / (\widehat{q}_{j+1/2} - q^*)$, which has a coordinate singularity at the equilibrium line $\widehat{q}_{j+1/2} = q^*$ passing through $\Omega_c$ (where row 1 of $R^{-1}_{j+1/2}$ vanishes). In `Papers/arxiv_2504_12153/Eigenstructure.lean`, `charRightMatrix` and `charLeftMatrix` formalize the exact Appendix B formulas under `q ≠ p.qStar`, while `charRightMatrixEquil` and `charLeftMatrixEquil` supply the unnormalized $(1, 0)^\top$ eigenvector chart valid at $q = q^*$; `Scheme.lean`'s `ptmCharMatrixPair` switches seamlessly between them so $R R^{-1} = I$ holds for all midpoint pairs in $\Omega_c$.
2. **Table 2 five-decimal rounding (`\label{tab1}`, lines 573–574):** In Tests 6R and 7L, rounding Table 1's $q^+ = 0.93186$ and Table 2's $q - q^* = 0.07778$ at $\rho = 0.0375$ to five decimal places leaves $q = 0.67778$ above $L_1(0.0375) = 0.6777796875$ by $3.125 \times 10^{-7}$ (`table2Right_5_upperBoundary_tol`).
3. **Section 4 simulation prose typos (`\label{sec4}`, lines 556 vs. 618 and 825 vs. 802/833/852):** Example 1 writes $[0, 800000]$ at line 556 and $[0, 80000]$ with $x_0 = 40000$ at line 618; Example 3 prints $T_{\mathrm{final}} = 250$ at line 825 while plotting and discussing $t \in [0, 500]$ (`example3RightRho` and `example3RightBC` in `Benchmarks.lean` are parameterized by `tFinal`).

## Source & Attribution

- **Title:** Central-Upwind Scheme for the Phase-Transition Traffic Flow Model
- **Authors:** Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng
- **Copyright:** Copyright © 2025 Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng (retained by the original authors under the license below).
- **Source:** [`https://arxiv.org/abs/2504.12153`](https://arxiv.org/abs/2504.12153) (`arXiv:2504.12153`, arXiv `math.NA`, staged source `CKMZ_PTM_Revised.tex`, dated 2025-06-30).
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) and legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties:** The source work and this adaptation are provided without warranties of any kind, as described in Section 5 of the CC BY 4.0 Public License ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 formalization files under `Papers/arxiv_2504_12153/`, `Papers/arxiv_2504_12153.lean`, and this `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. Mathematical definitions, Jacobian calculus, eigenstructure decompositions, phase-space projections, finite-volume central-upwind operators, conservation/stability proofs, and benchmark data specifications were translated and proved in Lean 4.
- **Non-Endorsement:** No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical structure and numerical method of *Central-Upwind Scheme for the Phase-Transition Traffic Flow Model* (`arXiv:2504.12153`) in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

**Scope disclosure:** Numerical PDE executions and time-space plots in Section 4 (Figures 2.1, 3.1, and 4.1–4.9) are empirical floating-point computations and are not executed inside Lean. Everything mathematical in Sections 2–4 and Appendices A–B is formalized symbolically: the Colombo-type phase-transition model and its genuine Fréchet Jacobians, characteristic eigenvalues and eigenvectors, the phase-space projection onto $L_f \cup \Omega_c$, the three-domain central-upwind finite-volume discretization with generalized minmod and characteristic limiting, exact mass conservation and free-flow invariant-domain stability under SSP-RK3 time integration, and the exact Table 1–2 and Examples 1–4 parameterizations and CFL conditions.

## Section-to-Module Mapping

| Source Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (`\label{sec2}`, Eqs. 2.1–2.6, Table 1 `\label{tab0}`) | [`Model.lean`](Papers/arxiv_2504_12153/Model.lean) | `TrafficFlowParams`, `IsAdmissible`, concrete `table1Params` instance, $V_f, V_c$, $q(\rho)$, boundary curves $L_1, L_2, L_3$, critical intersection $\rho^c_{\mathrm{cr}}$, $L_f$, $\Omega_c$, piecewise flux $\mathbf{F}(\mathbf{U})$, free-flow traveling-wave weak solution bridge, and genuine `HasFDerivAt` flux Jacobians. |
| Section 3 (lines 422–483) & Appendix B | [`Eigenstructure.lean`](Papers/arxiv_2504_12153/Eigenstructure.lean) | Free-flow and congested eigenvalues, characteristic polynomial factorizations, eigenvalue separation and $\lambda^c_1 \le \lambda^c_2 \le V_{c+} \le V_{\max}$, Appendix B eigenvector matrices $R, R^{-1}$, equilibrium chart at $q = q^*$, and midpoint non-degeneracy in $\Omega_c$. |
| Section 3.1 | [`Projection.lean`](Papers/arxiv_2504_12153/Projection.lean) | Literal (`projectStateRaw`) and boundary-closed (`projectState`) phase-space projections, density invariance, idempotence, and the $\rho = \rho^c_{\mathrm{cr}}$ counterexample. |
| Section 3, Appendix A, Appendix B, SSP-RK3 | [`Scheme.lean`](Papers/arxiv_2504_12153/Scheme.lean) | Domain I/II/III interface detection (Remark 3.1), three-domain generalized minmod and characteristic reconstructions, four-regime local propagation speeds $a^\pm$ (`a⁻ < a⁺`), central-upwind flux `ptmCuFlux`, semi-discrete ODE conservation, projected SSP-RK3 vehicle-mass conservation, and free-flow 2nd-order CU + SSP-RK3 invariant-domain stability. |
| Section 4 (`\label{sec4}`, Table 2 `\label{tab1}`, Examples 1–4) | [`Benchmarks.lean`](Papers/arxiv_2504_12153/Benchmarks.lean) | CFL `0.4` stability witnesses across meshes $\Delta x \in \{200, 25, 5, 5/4\}$, tight $\rho^c_{\mathrm{cr}}$ bounds, all 12 Riemann test states in Table 2 with speed/curve checks, and Examples 1–4 initial and boundary conditions. |
| Umbrella | [`../arxiv-2504.12153.lean`](Papers/arxiv_2504_12153/) | Public re-export of all five paper modules. |

Supporting reusable finite-volume infrastructure (three-argument `minmod3`, $\theta$-minmod MUSCL reconstruction, characteristic reconstruction, and Kurganov–Lin central-upwind flux with SSP-RK3 mass conservation) resides in [`PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/FiniteVolume/CentralUpwind.lean).

## Verification

All modules compile under Lean `v4.36.0` (`warningAsError = true`), pass `lake exe runLinter --no-build`, `lake exe module-system PaperLib Papers`, and `lake exe axioms --module` using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for the Section 3.1 boundary-case note and precision remarks.
