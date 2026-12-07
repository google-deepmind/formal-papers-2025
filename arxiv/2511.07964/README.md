# Standard versus Asymptotic Preserving Time Discretizations for the Poisson–Nernst–Planck System in the Quasi-Neutral Limit (`arXiv:2511.07964`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, algebraic transformations, weak-form and
differential–algebraic operator equivalences, spatial grid classifications, and Asymptotic
Preserving (AP) IMEX Runge–Kutta results from Clarissa Astuto, *"Standard versus Asymptotic
Preserving Time Discretizations for the Poisson-Nernst-Planck System in the Quasi-Neutral Limit"*
(`arXiv:2511.07964`, submitted 2026-04-27).

## Formalization Notes

1. **Level-set sign convention for the punctured domain $\Omega = R \setminus \mathcal{B}$** (`main_arx.tex`, Section 3.1 lines 248–254 and Appendix lines 851–853, `arXiv:2511.07964`):
   - **Note**: Section 3.1 (`main_arx.tex:248`) defines the computational fluid domain $\Omega = R \setminus \mathcal{B}$ as a rectangle $R = [-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$ with a central circular hole $\mathcal{B}$ of radius $r_{\mathcal{B}} > 0$, and the Appendix (`main_arx.tex:854`) denotes the complementary obstacle region in $R$ by $\Omega_c = R \setminus \Omega$. At the same time, `main_arx.tex:252` writes $\Omega = \{(x, y) : \phi(x, y) < 0\}$ while `main_arx.tex:852` sets $\phi(x, y) = \sqrt{(x - x_c)^2 + (y - y_c)^2} - r_{\mathcal{B}}$. With this definition of $\phi$, the strict sublevel set $\{(x, y) \in \mathrm{interior}(R) : \phi(x, y) < 0\}$ is the open circular hole $\mathcal{B} \cap \mathrm{interior}(R)$ rather than the punctured fluid domain $\Omega = \mathrm{interior}(R) \setminus \overline{\mathcal{B}}$.
   - **Compiling Lean counterexample**: For `benchBubbleCircle` ($x_c = y_c = 0$, $r_{\mathcal{B}} = 1/4$) inside $R = [-1/2, 1/2]^2$, the hole center $(0, 0)$ satisfies $\phi(0, 0) = -1/4 < 0$ and lies in `benchBubbleCircle.holeDiskOpens 1 1` (`zero_mem_benchHoleDisk` and `zero_not_mem_benchPuncturedBox` in `Papers/arxiv_2511_07964/GeometryAndInitialData.lean`), whereas the fluid point $(1/3, 0) \in R \setminus \mathcal{B}$ satisfies $\phi(1/3, 0) = 1/12 > 0$.
   - **Amended formalization**: Using the positive superlevel set $\{p \in \mathrm{interior}(R) : 0 < \phi(p)\}$ (equivalently $\{p \in \mathrm{interior}(R) : -\phi(p) < 0\}$), `SignedCircleLevelSet.puncturedBoxOpens` models $\mathrm{interior}(R) \setminus \overline{\mathcal{B}}$ and `fluidPoint_mem_benchPuncturedBox` proves $(1/3, 0) \in \mathrm{puncturedBoxOpens}\ 1\ 1$ (`Papers/arxiv_2511_07964/GeometryAndInitialData.lean`).

2. **Third-row mass reciprocals and sign in the species vectorial operator (`eq:vectorial1`)** (`main_arx.tex`, Section 3.2 line 412, compared with `eq:FEM_semidiscr_1` line 327 and `eq:vectorial2` line 425, `arXiv:2511.07964`):
   - **Note**: In `eq:FEM_semidiscr_1` (`main_arx.tex:327`), the discrete Poisson equation is $\varepsilon(\nabla \Phi_h, \nabla q_h)_{L^2(\Omega_h)} = (c_{+,h}/m_+ - c_{-,h}/m_-, q_h)_{L^2(\Omega_h)}$, i.e., $m_+^{-1} \mathbb{B} c_{+,h} - m_-^{-1} \mathbb{B} c_{-,h} - \varepsilon \mathbb{L} \Phi_h = 0$. In `eq:vectorial1` (`main_arx.tex:412`), the third row of $\Theta[\mathbf{Q}]$ is written $(\mathbb{B}[q_h], -\mathbb{B}[q_h], \varepsilon \mathbb{L}[q_h])$, omitting the species mass reciprocals $m_+^{-1}, m_-^{-1}$ and reversing the sign on $\varepsilon \mathbb{L}[q_h]$ relative to `eq:FEM_semidiscr_1` and `eq:vectorial2` (`main_arx.tex:425`, where the third row is $(0, -\mathbb{B}[q_h], \mathbb{L}[q_h])$ under $\mathcal{Q}_h = \varepsilon^{-1}(c_{+,h}/m_+ - c_{-,h}/m_-)$).
   - **Compiling Lean counterexample**: For any `AdimPnpCoeff` with $\varepsilon = 1$ (such as the Table 1 physical parameters `tableOneCoeff 1` where the dimensionless molar mass factors are $m_+ = 23 \neq 265 = m_-$) with identity operators $B_Q = L_Q = \mathrm{id}_{\mathbb{R}}$ and $(c_+, c_-, \Phi) = (-1, 0, 1)$, `vectorial1_unscaled_third_row_counterexample` (`Papers/arxiv_2511_07964/VariationalQNL.lean`) proves that $(-\varepsilon^{-1})(c_+ - c_- + \varepsilon \Phi) = 0 \neq m_+^{-1} + 1$ (which equals $1/23 + 1 = 24/23$ on `tableOneCoeff 1`).
   - **Amended formalization**: With the third row $m_+^{-1} B_Q c_+ - m_-^{-1} B_Q c_- - \varepsilon L_Q \Phi$ in `speciesBlockOp`, `blockOp_qnl_conj` and `speciesVectorialDAE_iff_qnlVectorialDAE` (`Papers/arxiv_2511_07964/VariationalQNL.lean`) prove exact block similarity between the species and QNL vectorial DAE systems.

## Source & Attribution

- **Title**: *Standard versus Asymptotic Preserving Time Discretizations for the Poisson-Nernst-Planck System in the Quasi-Neutral Limit*
- **Author(s)**: Clarissa Astuto
- **Copyright**: Copyright © 2026 Clarissa Astuto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07964 (`arXiv:2511.07964v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Mathematical Content**:
  - Dimensional and dimensionless Poisson–Nernst–Planck (PNP) parameter structures, Debye-length scaling $K$ and $\varepsilon = K^{-1}$, and Table 1 physical constants (Section 1, Table 1).
  - Pointwise and Sobolev-space Quasi-Neutral Limit (QNL) linear equivalences $(c_+, c_-) \simeq (\mathcal{C}, \mathcal{Q})$ and drift/diffusion recombination identities (Section 2).
  - Continuous variational problems in species variables (`pro:variational1`) and QNL variables (`pro:variational`) on $V = H^1(\Omega)$ and $Q = \{q \in H^1(\Omega) : \int_\Omega q = 0\}$, Galerkin semi-discrete formulations (`pro:variational1_h`, `pro:variational_h`), exact weak-form equivalence, $3 \times 3$ block-operator DAE similarity (`eq:vectorial1` $\leftrightarrow$ `eq:vectorial2`), and the 1D mesh Péclet stability condition (`eq:pec`–`eq:pec3`) (Section 3.1, Appendix).
  - General $s$-stage semi-implicit IMEX Runge–Kutta DAE stepping (`eq_imex`) with distinct explicit and implicit stage fluxes $(\mathbf{Q}_E^i, \mathbf{Q}_I^i)$, Asymptotic Preserving ($\varepsilon \to 0$) discrete constraint preservation for stiffly accurate DIRK–explicit IMEX schemes (both invertible-diagonal / Type I and zero-subdiagonal-first-column / ARS-padded Type II cases), frozen-drift additive DAE final-stage constraint preservation with nonlinear differential explicit terms, non-stationary nonlinear ill-prepared-data witnesses, the six Butcher tableaux I1–I6 (`IMEX-H(2,2,2)`, `IMEX-SA(2,2,2)`, `CK(3,3,2)`, `IMEX-SSP2(3,3,2)`, `IMEX-SSP3(4,3,3)`, `SI-IMEX(4,4,3)`) with order, $A$-stability, $L$-stability, and decimal residual bounds, and the decoupled standard time discretization (`eq:serial`–`eq:serial1`) (Section 3.2).
  - Punctured rectangular domain geometry $\Omega = R \setminus \mathcal{B}$, signed-distance level-set function $\phi$, ghost-FEM Cartesian grid node classification $\mathcal{N} = \mathcal{I} \sqcup \mathcal{G} \sqcup \mathcal{O}$ with snapping-back-to-grid criterion $|\phi(P)| < h^2$, and 2D Gaussian initial conditions (Sections 3.1 & 4, Appendix).
- **Excluded Empirical Content**: Section 4 reports numerical experiments (Richardson extrapolation error plots in Figures 3–5, per-iteration CPU timings in Table 2, and time-evolution concentration snapshots in Figures 6–11); these empirical simulation outputs are outside the scope of formal mathematical proof.

## Module & Source Mapping

| Source Location (`main_arx.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract, Section 1 (`eq_full_model`, `eq_full_model_adim`) | `Papers.arxiv_2511_07964.Parameters` | `DimPnpConstants`, `DebyeScalingParams`, `AdimPnpCoeff`, `AdimPnpCoeff.dEff`, `AdimPnpCoeff.dEff_eq_harmonic` |
| Section 2 (`sec:QNL`, `eq_CQP_system`), Table 1 (`table_parameters`) | `Papers.arxiv_2511_07964.Parameters` | `AdimPnpCoeff.qnlEquiv`, `AdimPnpCoeff.qnl_drift_recomb`, `AdimPnpCoeff.qnl_diffusion_recomb`, `tableOneCoeff`, `tableOneDebyeWitness`, `tableOneDimWitness` |
| Section 3.1 (`pro:variational1`, `pro:variational`, `eq:pec`–`eq:pec3`), Section 3.2 (`eq:vectorial1`, `eq:vectorial2`), Appendix (`pro:variational1_h`, `pro:variational_h`) | `Papers.arxiv_2511_07964.VariationalQNL` | `PnpSobolevSpace`, `qnlPotentialSubspace`, `IsSpeciesVariationalSol`, `IsQnlVariationalSol`, `isSpeciesVariationalSol_iff_isQnlVariationalSol`, `isSpeciesGalerkinSol_iff_isQnlGalerkinSol`, `speciesVectorialDAE_iff_qnlVectorialDAE`, `peclet_threshold_iff`, `peclet_concentration_bound` |
| Section 3.2 (`eq_imex`, Tableaux I1–I6, `eq:serial`–`eq:serial1`) | `Papers.arxiv_2511_07964.ImexSchemes` | `IsImexFluxStageSolution`, `IsImexFluxStepUpdate`, `qnlLimitFrozenDriftOp`, `qnl_imex_ap_constraint_preservation`, `qnl_imex_ap_constraint_preservation_of_firstColZero`, `qnl_imex_ap_constraint_preservation_of_isDAEStageSolution`, `imexH222Tableau`, `imexSA222Tableau`, `ck332Tableau`, `imexSSP2332Tableau`, `imexSSP3433Tableau`, `siImex443Tableau`, `IsDecoupledStandardStep`, `isDecoupledStandardStep_iff_linearSystem` |
| Section 3.1, Section 4 (`eq_initial_2D`), Appendix (`sec:app_space_discr`) | `Papers.arxiv_2511_07964.GeometryAndInitialData` | `SignedCircleLevelSet`, `SignedCircleLevelSet.puncturedBoxOpens`, `ghostOf`, `SignedCircleLevelSet.snappedInternalNodes`, `gaussianInitConc`, `gaussianInitQnlC`, `gaussianInitQnlQ`, `abs_eps_mul_gaussianInitQnlQ_lt_gaussianInitQnlC`, `benchBubbleCircle` |
