# Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems (`arXiv:2511.20150v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory and worked examples from Matthias Ehrhardt, Michael Günther, and Daniel Ševčovič, *"Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems"* ([`arXiv:2511.20150v1`](https://arxiv.org/abs/2511.20150), dated `2025-11-25`, staged in `arXiv_preprint.tex`).

## Source & Attribution

- **Title**: *Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems*
- **Author(s)**: Matthias Ehrhardt, Michael Günther, Daniel Ševčovič
- **Copyright**: Copyright © 2025 Matthias Ehrhardt, Michael Günther, Daniel Ševčovič (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20150 (`arXiv:2511.20150v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (Apache-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Canonical carriers**: Built directly on `Mathlib` matrices/derivatives and upstream port-Hamiltonian infrastructure (`PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian` and `PaperLib.Analysis.Matrix.SpectralPseudoinverse`), with bridges `IsSpecialPHSystem.toIsPortHamiltonian` and `IsSpecialPHTrajectoryOn.toIsPortHamiltonianTrajectoryOn` connecting the general `E(x) ẋ` formulation to `Dynamics.IsPortHamiltonian`.
- **Source coverage**: Formalizes all compiled mathematical definitions, structural identities, coupling/decoupling equivalences, remarks, and Examples 1–3 across Sections 2–4 (`arXiv_preprint.tex:164–1224`), together with non-degenerate witnesses (`generalPH_nonvacuity_witness`, `specialPH_nonvacuity_witness`, `ex1_nonvacuity_witness`). Sections 1, 5, and 6 are prose discussions with no formal claims. External visual assets (`imacm-logo-pos_23.jpg`, `two-masses-two-dampers_three-springs.pdf`, omitted from the staged source archive) fall outside the mathematical text (Example 1's matrices and Hamiltonian are written out explicitly in the compiled TeX).
- **Local statement repairs**: Eight local sign, index, and `1/2`-factor discrepancies in compiled Sections 3–4 are documented under [`## Formalization Notes`](#formalization-notes), each paired with a formal standard-Lean-axioms counterexample and sharp repair so that all downstream equivalences hold.

## Module Map

| Module | Source Section | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv-2511.20150.lean`](Papers/arxiv_2511_20150/) | Umbrella | Imports all five modules under `Papers.arxiv_2511_20150` |
| [`Defs.lean`](Papers/arxiv_2511_20150/Defs.lean) | Section 2 ("Port-Hamiltonian ODE systems") | `gammaMatrix`, `wMatrix`, `IsGeneralPHSystem`, `IsGeneralPHTrajectoryOn`, `hasDerivAt_H_comp_generalPH`, `H_sub_H_le_integral_generalPH`, `wMatrix_zero_posSemidef_iff`, `wMatrix_zero_indefinite_of_ne_zero`, `IsSpecialPHSystem`, `H_sub_H_le_integral_specialPH`, `IsSpecialPHSystem.toIsPortHamiltonian`, `specialPH_nonvacuity_witness`, `generalPH_nonvacuity_witness` |
| [`Coupling.lean`](Papers/arxiv_2511_20150/Coupling.lean) | Section 3 ("Coupling Port-Hamiltonian ODE Systems") | `coupledE`, `coupledJ`, `coupledR`, `coupled_isSpecialPHSystem`, `coupled_trajectory_iff`, `coupled_internal_power_eq_zero`, `coupled_residual_erratum`, `symPart`, `skewPart`, `coupledSymmSkew_isSpecialPHSystem`, `coupledSymmSkew_trajectory_iff`, `not_posSemidef_coupledRSymmSkew_witness`, `equivDaeJ`, `equivDaeR`, `equivDaeB`, `equivDae_eq_iff`, `equivDae_eq_iff_port`, `equivDae_of_remark1` |
| [`Decoupling.lean`](Papers/arxiv_2511_20150/Decoupling.lean) | Section 4 ("Decoupling pHODE systems") | `trafoE`, `trafoJ`, `trafoR`, `trafoB`, `trafoZ`, `trafoSystem_isSpecialPHSystem`, `trafoTrajectory_iff`, `trafoTrajectory_iff_comp`, `IsDecoupledTrajectoryOn`, `decoupled_subsystem_isSpecialPHSystem`, `decouple_case1_coupled_isSpecialPHSystem`, `decouple_case1_trajectory_iff`, `decouple_case2_trajectory_iff`, `decouple_case2_not_skewSymm`, `decouple_case2_equivDae`, `decouple_case3_trajectory_iff`, `decouple_case3_implication_repaired`, `decouple_case3_canonical_choice`, `decouple_case3_skewSymm_remark`, `decouple_case3_literal_symmC_erratum`, `decouple_case3_literal_swapped_erratum` |
| [`ExamplesMechanics.lean`](Papers/arxiv_2511_20150/ExamplesMechanics.lean) | Section 4, Example 1 (`lines 474–614, 728–765`) | `ex1_isSpecialPHSystem`, `ex1_dissipation_le_zero`, `ex1_autonomous_trajectory_iff`, `ex1_nonvacuity_witness`, `ex1S1_H₂_erratum`, `ex1S1_H_add`, `ex1S1_subsystems_isSpecialPHSystem`, `ex1S1a_trajectory_iff`, `ex1S1b_offDiag_eq`, `ex1S1b_trajectory_iff`, `ex1S2_subsystems_isSpecialPHSystem`, `ex1S2_B₂_erratum`, `ex1S2_B₂_repaired_eq`, `ex1S2_trajectory_iff` |
| [`ExamplesPhysics.lean`](Papers/arxiv_2511_20150/ExamplesPhysics.lean) | Section 4, Examples 2–3 (`lines 984–1224`) | `poro_isSpecialPHSystem`, `poro_subsystems_isSpecialPHSystem`, `poro_output_eq`, `poroH_nonneg`, `poroCHatRep`, `poro_offDiag_compat`, `poro_decouple_trajectory_iff`, `poro_literal_coupling_sign_erratum`, `maxwell_isSpecialPHSystem`, `maxwell_subsystems_isSpecialPHSystem`, `maxwell_output_eq`, `maxwellB₁_transpose_mulVec`, `maxwellBHat₁_transpose_mulVec`, `maxwellHRep_nonneg`, `maxwell_hamiltonian_erratum`, `maxwell_subsystem1_sign_erratum`, `maxwellCHat`, `maxwell_offDiag_compat`, `maxwell_decouple_trajectory_iff` |

## Formalization Notes

Eight local sign, index, and `1/2`-factor discrepancies in the compiled preprint (`arXiv:2511.20150v1`, `arXiv_preprint.tex`) are confirmed by explicit counterexamples strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharply repaired so that all downstream equivalences hold:

1. **Additive residual term $r_i(x_i)$ in coupled subsystems (`arXiv_preprint.tex:228`, `arXiv:2511.20150v1`)**:
   - Section 3 displays the coupled subsystem equations with an additive term $+ r_i(x_i)$ on the left-hand side, whereas the special pHODE (Section 2, eq. `pHODE.special`, lines 215–218) and the condensed monolithic system (Section 3, eq. `cond.ph.dae`, lines 257–260) omit $r$.
   - `Papers.arxiv_2511_20150.coupled_residual_erratum` ([`Coupling.lean`](Papers/arxiv_2511_20150/Coupling.lean)) proves that whenever any subsystem satisfies the equation with $r_i(x_i) \neq 0$, the condensed monolithic equation without $r$ fails.
   - Setting $r_i = 0$ aligns Section 3 with eq. `pHODE.special` and yields exact trajectory equivalence in `Papers.arxiv_2511_20150.coupled_trajectory_iff`.

2. **Case 3 lower-triangular blocks of $\hat{C}$ (`arXiv_preprint.tex:431–436`, `arXiv:2511.20150v1`)**:
   - The Case 3 decoupling equation (Section 4, eq. `decoupled.case3`) displays the $(j, i)$ lower-triangular block of $\hat{C}$ as $+\hat{C}_{ij}^\top$, forcing $\hat{C}$ to be symmetric ($\hat{C}_{ji} = \hat{C}_{ij}^\top$) rather than allowing general off-diagonal blocks $\hat{C}_{ji}$ (or $-\hat{C}_{ij}^\top$ when $\tilde{R}_{ij} = 0$, as in lines 454–462).
   - `Papers.arxiv_2511_20150.decouple_case3_literal_symmC_erratum` ([`Decoupling.lean`](Papers/arxiv_2511_20150/Decoupling.lean)) shows on `Fin 2 × Fin 1` with skew-symmetric $\tilde{J} = \begin{bmatrix}0 & -1\\ 1 & 0\end{bmatrix}$ and $\tilde{R} = 0$ that no $\hat{B}_i, \hat{C}$ with $\hat{C}_{ji} = +\hat{C}_{ij}^\top$ can satisfy $(\tilde{J} - \tilde{R})_{ij} = -\hat{B}_i \hat{C}_{ij} \hat{B}_j^\top$.
   - Allowing general off-diagonal blocks $\hat{C}_{ij}$ (and $-\hat{C}_{ij}^\top$ when $\tilde{R}_{ij} = 0$) yields `Papers.arxiv_2511_20150.decouple_case3_trajectory_iff` and `Papers.arxiv_2511_20150.decouple_case3_skewSymm_remark`.

3. **Swapped symmetric and skew-symmetric parts in the Case 3 implication (`arXiv_preprint.tex:442–444`, `arXiv:2511.20150v1`)**:
   - The Case 3 implication writes that $\tilde{J}_{ij} - \tilde{R}_{ij} = -\hat{B}_i \hat{C}_{ij} \hat{B}_j^\top$ implies $\tilde{J}_{ij} = -\hat{B}_i \hat{C}^{\mathrm{symm}}_{ij} \hat{B}_j^\top$ and $\tilde{R}_{ij} = \hat{B}_i \hat{C}^{\mathrm{skew\text{-}symm}}_{ij} \hat{B}_j^\top$, reversing the symmetric and skew-symmetric parts of $\hat{C}$.
   - `Papers.arxiv_2511_20150.decouple_case3_literal_swapped_erratum` ([`Decoupling.lean`](Papers/arxiv_2511_20150/Decoupling.lean)) exhibits a `Fin 2 × Fin 1` witness ($\tilde{J} = \begin{bmatrix}0 & 1\\ -1 & 0\end{bmatrix}$, $\tilde{R} = \begin{bmatrix}1 & 1\\ 1 & 1\end{bmatrix} \succeq 0$, $\hat{B}_i = 1$, $\hat{C} = \begin{bmatrix}0 & 0\\ 2 & 0\end{bmatrix}$) satisfying the Case 3 hypothesis for all $i \neq j$ while violating both literal swapped equalities.
   - `Papers.arxiv_2511_20150.decouple_case3_implication_repaired` proves the sharp identities $\tilde{J}_{ij} = -\hat{B}_i (\mathrm{skewPart}\,\hat{C})_{ij} \hat{B}_j^\top$ and $\tilde{R}_{ij} = \hat{B}_i (\mathrm{symPart}\,\hat{C})_{ij} \hat{B}_j^\top$.

4. **Mass index $1/m_1$ in Example 1, Splitting 1 Hamiltonian $H_2$ (`arXiv_preprint.tex:547`, `arXiv:2511.20150v1`)**:
   - In Splitting 1 of Example 1, the subsystem Hamiltonian $H_2(x_2)$ prints $1/m_1$ instead of $1/m_2$ in its $(1, 1)$ diagonal weight.
   - `Papers.arxiv_2511_20150.ex1S1_H₂_erratum` ([`ExamplesMechanics.lean`](Papers/arxiv_2511_20150/ExamplesMechanics.lean)) exhibits positive parameters ($m_1 = 1, m_2 = 2, K_1 = K = K_2 = 1$) where $H_1(x_1) + H_2^{\mathrm{lit}}(x_2) \neq H(x_1, x_2)$.
   - Replacing $1/m_1$ by $1/m_2$ in `ex1S1H₂` restores $H_1 + H_2 = H$ (`ex1S1_H_add`) and the subsystem pHODE properties (`ex1S1_subsystems_isSpecialPHSystem`).

5. **Port matrix $B_2$ row placement in Example 1, Splitting 2 (`arXiv_preprint.tex:755–758`, `arXiv:2511.20150v1`)**:
   - In Splitting 2 of Example 1, $B_2$ is printed as `[[-1, 1], [0, 1], [1, 0]]`, for which $B_1 C_{12} B_2^\top = [[1, 1, 0], [-1, 0, 1]] \neq -J_{12} = [[1, 1, 0], [0, -1, 1]]$.
   - `Papers.arxiv_2511_20150.ex1S2_B₂_erratum` ([`ExamplesMechanics.lean`](Papers/arxiv_2511_20150/ExamplesMechanics.lean)) proves `ex1S2B₁ * ex1S2C₁₂ * ex1S2B₂Litᵀ ≠ -ex1S2J₁₂`.
   - Swapping the first two entries of the first column of $B_2$ to `[[0, 1], [-1, 1], [1, 0]]` (`ex1S2B₂Rep`) restores $B_1 C_{12} B_2^\top = -J_{12}$ (`ex1S2_B₂_repaired_eq`) and trajectory equivalence (`ex1S2_trajectory_iff`).

6. **Coupling matrix sign in Example 2 (Poroelastic network model, `arXiv_preprint.tex:1059–1061`, `arXiv:2511.20150v1`)**:
   - The poroelastic decoupling writes $\hat{C} = [[0, I], [-I, 0]]$ with $\hat{B}_1 = [\alpha D^\top; 0]$ and $\hat{B}_2 = I$, giving $-\hat{B}_1 \hat{C}_{12} \hat{B}_2^\top = -[\alpha D^\top; 0]$, opposite in sign to $J_{12} = [\alpha D^\top; 0]$.
   - `Papers.arxiv_2511_20150.poro_literal_coupling_sign_erratum` ([`ExamplesPhysics.lean`](Papers/arxiv_2511_20150/ExamplesPhysics.lean)) proves the block mismatch on `Fin 1` unit parameters and exhibits a constant monolithic trajectory ($w = 0, v = 0, p = 1, f = -1, g = 1$) admitting no decoupled trajectory under the literal $\hat{C}$.
   - Using `poroCHatRep = [[0, -I], [I, 0]]` restores off-diagonal compatibility (`poro_offDiag_compat`) and full trajectory equivalence (`poro_decouple_trajectory_iff`).

7. **Omitted $1/2$ factor in Maxwell Hamiltonians $H$ and $H_1$ (`arXiv_preprint.tex:1133, 1150`, `arXiv:2511.20150v1`)**:
   - Both $H$ (Section 4, Example 3, eq. `Hamiltonian_Maxwell`) and $H_1$ omit the factor $1/2$ on $d_t a^\top M_\varepsilon d_t a$, causing $\nabla H$ to differ from $E_{\mathrm{Maxwell}}^\top x$ by $M_\varepsilon d_t a$.
   - `Papers.arxiv_2511_20150.maxwell_hamiltonian_erratum_general` and `Papers.arxiv_2511_20150.maxwell_hamiltonian_erratum` ([`ExamplesPhysics.lean`](Papers/arxiv_2511_20150/ExamplesPhysics.lean)) prove that `maxwellHLit` fails `HasFDerivAt` with derivative `dotProductCLM ((maxwellE ...)ᵀ *ᵥ x)` whenever $M_\varepsilon d_t a \neq 0$, exhibited explicitly on `Fin 1`.
   - Restoring $1/2$ (`maxwellHRep`, `maxwellH₁Rep`) recovers `HasFDerivAt` (`maxwellHRep_hasFDerivAt`) and `maxwell_isSpecialPHSystem`.

8. **Dissipation term sign $+R_1$ in Maxwell Subsystem 1 (`arXiv_preprint.tex:1166–1169`, `arXiv:2511.20150v1`)**:
   - The split Subsystem 1 display writes $+R_1 [d_t a; \varphi]$ on the right-hand side instead of $-R_1 [d_t a; \varphi]$.
   - `Papers.arxiv_2511_20150.maxwell_subsystem1_sign_erratum_general` and `Papers.arxiv_2511_20150.maxwell_subsystem1_sign_erratum` ([`ExamplesPhysics.lean`](Papers/arxiv_2511_20150/ExamplesPhysics.lean)) prove `maxwellR₁ 1 G *ᵥ z₁ ≠ -(maxwellR₁ 1 G *ᵥ z₁)` whenever $d_t a + G\varphi \neq 0$, and exhibit a constant monolithic trajectory on `Fin 1` failing the literal $+R_1$ Subsystem 1 equation.
   - Using $-R_1$ in Subsystem 1 (together with `maxwellHRep`) yields full trajectory equivalence (`maxwell_decouple_trajectory_iff`).

Minor notational normalizations applied uniformly across the formalization: port vector dimension $m$ and matrix column count $p$ in Section 2 (`arXiv_preprint.tex:178–182`) represent the same port index type; in Section 3 (`arXiv_preprint.tex:244, 248, 263, 266`), $\hat{u}_k, \hat{y}_k$ denote $\hat{u}_s, \hat{y}_s$, $\hat{B}$ denotes $\mathrm{diag}(\hat{B}_1, \ldots, \hat{B}_s)$, and the off-diagonal coupling block is $-\hat{B}\hat{C}\hat{B}^\top$ (`coupledJ_offDiag_block`); in Section 4, minor index/tilde slips (`arXiv_preprint.tex:341, 349, 357, 385, 389, 392, 451`) are normalized to the intended block notation; and in Example 2 (`arXiv_preprint.tex:1027–1053`), $\dot{u}(t)$ stands for $\dot{v}(t)$ and the external port terms $B_f f$ and $B_g g$ are retained in `poro_decouple_trajectory_iff` so the equivalence holds for nonzero external inputs and outputs.

## Verification

Verified on the frozen repository `HEAD` under standard Lean axioms using:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2511_20150'
```
