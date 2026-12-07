# Non-Collocated Vibration Absorption Using Delayed Resonator (`arXiv:2504.01812v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, resonant–target–vibrating block decomposition,
pole-to-zero transfer theorem, Weinstein–Aronszajn tuning synthesis, and three-cart case study of
Kuře, Peichl, Bušek, Olgac, and Vyhlídal (`arXiv:2504.01812v1`). All formalized theorems are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing
`modal_main_Automatica.tex` (`arXiv:2504.01812v1`) in Lean 4,
together with formal counterexample witnesses in [`NonVacuityAndErrata.lean`](Papers/arxiv_2504_01812/NonVacuityAndErrata.lean).

### 1. Typographical Misprint in the Explicit Formula for `p(jω)`

- **Source location**: Section 3, unnumbered equation immediately following Eq. (21) (`modal_main_Automatica.tex`, lines 336–338).
- **Note**: Substituting $s = \jmath\omega$ into the Weinstein–Aronszajn condition $1 - g e_a^\mathsf{T} (M_\mathrm{R} s^2 + C_\mathrm{R} s + K_\mathrm{R})^{-1} b_u e^{-s\tau} = 0$ (Eq. (20)) yields $g e^{-\jmath\omega\tau} = \bigl(e_a^\mathsf{T} (M_\mathrm{R}(\jmath\omega)^2 + C_\mathrm{R}(\jmath\omega) + K_\mathrm{R})^{-1} b_u\bigr)^{-1}$. The unnumbered display following Eq. (21) omits the outer scalar reciprocal $(\cdot)^{-1}$ and prints the disturbance input vector $b_f$ instead of the resonator actuator vector $b_u$.
- **Formal witness**: `Papers.arxiv_2504_01812.erratum_tuning_formula_misprint` in [`NonVacuityAndErrata.lean`](Papers/arxiv_2504_01812/NonVacuityAndErrata.lean) shows that for the Section 4 testbed (`d = 3`, target `n = 0`) at $\omega = 2\pi \cdot 4.20$, the literal printed expression $e_a^\mathsf{T} D_\mathrm{R}(\jmath\omega)^{-1} b_f$ vanishes identically (because $b_f$ has zero support in the resonant block), whereas the true reciprocal compliance `tuningValue` is nonzero.
- **Formalization treatment**: `MassSpringDamperChain.tuningValue` in [`ResonatorTuning.lean`](Papers/arxiv_2504_01812/ResonatorTuning.lean) is defined directly from Eq. (20) as `(e_aᵀ D_R(iω)⁻¹ b_u)⁻¹`.

### 2. Implicit Ordering Condition `p ≤ n` and Collocated Boundary Term in Eq. (10)

- **Source location**: Section 3, Eq. (10) (`modal_main_Automatica.tex`, lines 225–233) and Proposition 1 (lines 243–250).
- **Note**: Eq. (10) writes the closed-loop characteristic matrix $R(s; g, \tau)$ in $3 \times 3$ block form with zero `(1, 3)` and `(3, 1)` blocks between the resonant (`R`) and vibrating (`V`) substructures without restating the deployment ordering assumption $p \le n$ depicted in Fig. 1. When $p > n$, the absorber spring-damper coupling and control vector $B_u = E_a - E_p$ place nonzero entries in the `(1, 3)` and `(3, 1)` off-diagonal blocks (row/column $0$ vs. row/column $p + 1 > n + 1$), so the block decomposition Eq. (10) does not hold and its Schur-complement proof of Proposition 1 requires $p \le n$. Additionally, in the collocated boundary case $p = n$, the `(2, 1)` block equals $a_\mathrm{R}^\mathsf{T}(s) + g e^{-s\tau} e_1^\mathsf{T}$ rather than $a_\mathrm{R}^\mathsf{T}(s)$ whenever $g \neq 0$.
- **Formal witness**: `Papers.arxiv_2504_01812.erratum_block_zero_requires_absorber_le_target` in [`NonVacuityAndErrata.lean`](Papers/arxiv_2504_01812/NonVacuityAndErrata.lean) constructs a physical 3-mass chain (`counterexampleAbsorberChain`, `IsPhysical`) with absorber attached at $p = 3$ (`absorberPos = 2`) and target $n = 1$ (`n = 0`), proving that the `(1, 3)` entry `R(0; 2, 0)_{0, 3}` equals `-1 ≠ 0`, the `(3, 1)` entry `R(0; 2, 0)_{3, 0}` equals `1 ≠ 0`, and `det(R(0; 2, 0)) ≠ 0`. In addition, `Papers.arxiv_2504_01812.erratum_collocated_target_row` witnesses on `experimentalCartChain` (`p = n = 1`) that `targetResonantRow 0 0 1 0 0 ≠ targetResonantCoupling 0 0 0`.
- **Formalization treatment**: `charMatrix_reindex_eq_fromBlocks3`, `borderedDet_factorization`, `targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero`, and `complete_vibration_suppression` explicitly require `ch.absorberPos ≤ n`, while `targetResonantRow` records the exact `(2, 1)` block in both the collocated (`p = n`) and non-collocated (`p < n`) cases.

### 3. Singularity of `A_R(s; g, τ)` in the Schur-Complement Proof of Proposition 1

- **Source location**: Proof of Proposition 1 (`modal_main_Automatica.tex`, lines 264–313).
- **Note**: To establish that every root of $\det(A_\mathrm{R}(s; g, \tau)) = 0$ is a root of the Rosenbrock determinant $z(s; g, \tau) = 0$, the proof expands Schur complements involving $A_\mathrm{R}^{-1}(s; g, \tau)$ under the explicit assumption that $A_\mathrm{R}(s; g, \tau)$ is invertible—a condition violated at the exact roots $\det(A_\mathrm{R}(s; g, \tau)) = 0$ of interest.
- **Formal witness**: `Papers.arxiv_2504_01812.erratum_prop1_singular_resonant_block` in [`NonVacuityAndErrata.lean`](Papers/arxiv_2504_01812/NonVacuityAndErrata.lean) verifies on `experimentalCartChain` (`n = 0`, $\omega = 2\pi \cdot 4.20$, branch $k = 1$) that $\det(A_\mathrm{R}(\jmath\omega; g, \tau)) = 0$ (so $A_\mathrm{R}(\jmath\omega; g, \tau)$ is non-invertible), yet the transfer-zero conclusion of Proposition 1 holds on the invertible overall locus $\det(R(\jmath\omega; g, \tau)) \neq 0$.
- **Formalization treatment**: `borderedDet_factorization` in [`BlockDecomposition.lean`](Papers/arxiv_2504_01812/BlockDecomposition.lean) establishes the identity `z(s; g, τ) = det(A_R(s; g, τ)) * vibratingCofactorDet(s)` unconditionally for all `s : ℂ` via Zariski density of invertible perturbations `A_R + t I`, requiring only `(ch.charMatrix s g τ).det ≠ 0` to deduce `P(s; g, τ) = 0`.

## Source & Attribution

- **Title**: *Non-collocated vibration absorption using delayed resonator for spectral and spacial tuning -- analysis and experimental validation*
- **Author(s)**: Matěj Kuře, Adam Peichl, Jaroslav Bušek, Nejat Olgac, Tomáš Vyhlídal
- **Copyright**: Copyright © 2024 by the authors (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2504.01812 (`arXiv:2504.01812v1`); arXiv `eess.SY` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2504_01812.lean`](Papers/arxiv_2504_01812/): Root export module importing all five submodules.
- [`Papers/arxiv_2504_01812/ChainModel.lean`](Papers/arxiv_2504_01812/ChainModel.lean):
  - `MassSpringDamperChain` and `MassSpringDamperChain.IsPhysical`: arbitrary `d`-mass linearly chained mechanical structure with absorber `(m_a, k_a, c_a)` attached at `absorberPos : Fin d`.
  - `chainCouplingMatrix_eq_sum_vecMulVec`: rank-one outer-product sum decomposition and symmetry of the stiffness and damping matrices `K` and `C`.
  - `MassSpringDamperChain.charMatrix` and `MassSpringDamperChain.targetTransferFun`: closed-loop characteristic matrix `R(s; g, τ) = M s² + C s + K - g B_u E_aᵀ e^{-sτ}` and transfer function `P(s; g, τ) = E_Tᵀ R(s; g, τ)⁻¹ B_f`.
  - `MassSpringDamperChain.harmonicSteadyState_ode` and `MassSpringDamperChain.harmonicSteadyState_target_eq_zero`: time-domain harmonic steady-state solution of the delayed differential equation and complete target displacement annihilation `x_{n+1}(t) = 0` when `P(iω; g, τ) = 0`.
- [`Papers/arxiv_2504_01812/BlockDecomposition.lean`](Papers/arxiv_2504_01812/BlockDecomposition.lean):
  - `rtvEquiv` and `MassSpringDamperChain.charMatrix_reindex_eq_fromBlocks3`: resonant–target–vibrating (`R`–`T`–`V`) `3 × 3` block decomposition of `R(s; g, τ)` when `absorberPos ≤ n`.
  - `MassSpringDamperChain.borderedMatrix`, `MassSpringDamperChain.borderedDet`, `MassSpringDamperChain.borderedDet_eq_det_mul_targetTransferFun`, and `MassSpringDamperChain.borderedDet_factorization`: Rosenbrock system matrix and unconditional polynomial factorization `z(s; g, τ) = det(A_R(s; g, τ)) * vibratingCofactorDet(s)` for all `s : ℂ`.
  - `MassSpringDamperChain.targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero`: Proposition 1 proving that every root of `det(A_R(s; g, τ)) = 0` on the invertible locus `det(R(s; g, τ)) ≠ 0` is a transmission zero `P(s; g, τ) = 0`.
- [`Papers/arxiv_2504_01812/ResonatorTuning.lean`](Papers/arxiv_2504_01812/ResonatorTuning.lean):
  - `MassSpringDamperChain.resonantCompliance`, `MassSpringDamperChain.det_resonantCharMatrix_eq`, and `MassSpringDamperChain.det_resonantCharMatrix_eq_zero_iff`: Weinstein–Aronszajn rank-one determinant reduction.
  - `MassSpringDamperChain.tuningValue`, `MassSpringDamperChain.positiveGainBranch`, `MassSpringDamperChain.negativeGainBranch`, `MassSpringDamperChain.det_resonantCharMatrix_imag_eq_zero_iff`, and `MassSpringDamperChain.det_resonantCharMatrix_neg_imag_eq_zero`: complete `iff` characterization of all real `(g, τ)` placing conjugate resonant poles at `±iω`.
  - `MassSpringDamperChain.overallSpectralAbscissa`, `MassSpringDamperChain.resonantSpectralAbscissa`, `MassSpringDamperChain.IsOverallStable`, `MassSpringDamperChain.IsResonantMarginallyStable`, and `MassSpringDamperChain.complete_vibration_suppression`: end-to-end stability and complete vibration suppression theorem.
- [`Papers/arxiv_2504_01812/CaseStudy.lean`](Papers/arxiv_2504_01812/CaseStudy.lean):
  - `MassSpringDamperChain.det_openLoopResonant_imag_ne_zero`: proves `det(D_R(iω)) ≠ 0` for every physically valid chain (`IsPhysical`), every target `n : Fin d`, and every real frequency `ω : ℝ`.
  - `experimentalCartChain`, `experimentalCartChain_isPhysical`, `experimentalCartChain_massMatrix`,
    `experimentalCartChain_dampingMatrix`, `experimentalCartChain_stiffnessMatrix`,
    `experimentalCartChain_input_vecs`, `experimentalCartChain_output_vecs`, and `experimentalCartChain_negativeGainBranch_poles`: the 3-cart experimental setup of Section 4 and Table 1 (`d = 3`, `p = 1`), exact `4 × 4` structural matrices, input/output vectors, non-vanishing resonant compliance at `4.20 Hz` and `8.30 Hz` across all three targets `m_1, m_2, m_3`, and conjugate pole / transfer-zero assignment.
- [`Papers/arxiv_2504_01812/NonVacuityAndErrata.lean`](Papers/arxiv_2504_01812/NonVacuityAndErrata.lean):
  - `exists_physical_chain_complete_suppression`: constructive intended-domain non-vacuity witness showing all hypotheses of `complete_vibration_suppression` hold jointly on a physical chain.
  - `erratum_tuning_formula_misprint`, `erratum_block_zero_requires_absorber_le_target`, `erratum_collocated_target_row`, and `erratum_prop1_singular_resonant_block`: formal witnesses for the source discrepancies documented in `## Formalization Notes`.

## Scope Notes

- All symbolic models, algebraic identities, Proposition 1, Weinstein–Aronszajn tuning branches, spectral abscissa definitions, and the 3-cart setup of Sections 2–4 are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- External numerical spectral-abscissa grid computations performed with MATLAB's `tds_sa` (TDS-CONTROL toolbox, `Eqs. (29)–(30)` and Fig. 3), rounded floating-point gain/delay values in `Eqs. (31)–(36)`, amplitude frequency-response plots in Fig. 4, physical voice-coil/FPGA measurements in Figs. 5–8, and the `8.30 Hz` ODE45 simulation in Fig. 9 are empirical/numerical evaluations outside the scope of symbolic theorem proving.
- Three minor statement discrepancies in `arXiv:2504.01812v1` are documented with formal counterexamples in `## Formalization Notes`.
