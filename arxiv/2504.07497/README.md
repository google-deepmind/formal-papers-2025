# Quantum Determinant Estimation (`arXiv:2504.07497`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Quantum Determinant Estimation** by J. Agerskov and
K. Splittorff (`arXiv:2504.07497v2`), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Quantum Determinant Estimation*
- **Author(s)**: J. Agerskov, K. Splittorff
- **Copyright**: Copyright © 2025 J. Agerskov, K. Splittorff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07497 (`arXiv:2504.07497v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper introduces the **Quantum Determinant Estimation (QDE)** algorithm for estimating the
phase $\phi_U$ of $\det(U) = e^{i \phi_U}$ for a unitary matrix $U \in U(N)$ without preparing any
eigenstate of $U$. All mathematical results of Sections 2–6 and Appendix A are formalized faithfully
in `namespace Papers.arxiv_2504_07497`, reusing canonical upstream carriers from `Mathlib`,
`TauCeti`, and `CslibFrontier` (`Matrix.unitaryGroup`, `Matrix.orthogonalGroup`,
`TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`, `CFC.sqrt`, `Cslib.Quantum.qft`,
`Cslib.Quantum.ket`, `Cslib.Quantum.prodState`, `Cslib.Quantum.measure`,
`Cslib.Quantum.hadamardTransform`, `Cslib.Quantum.tensorPowerApply`, and `Cslib.Quantum.Circuit`).
Section 7 (the exploratory extension to contractions $\|A\| \le 1$) is formalized in full together
with two clarifications documented in `## Formalization Notes` below.

## Module Structure & Source Correspondence

| Source Reference (`arXiv:2504.07497v2`) | Module | Key Declarations (`Papers.arxiv_2504_07497.*`) |
| :--- | :--- | :--- |
| Appendix A, Eqs. (A2)–(A3) | `Papers/arxiv_2504_07497/AntisymmetricState.lean` | `leviCivita`, `det_eq_sum_leviCivita`, `sum_leviCivita_mul_prod_eq_det_mul_leviCivita` |
| §2 Eq. (2), §4 Eq. (4), §5 Eq. (5), Appendix A Eq. (A1) | `Papers/arxiv_2504_07497/AntisymmetricState.lean` | `tensorPowerMatrix`, `tensorPowerUnitary`, `unnormAsymState`, `asymState`, `norm_asymState`, `tensorPowerMatrix_mulVec_unnormAsymState`, `sum_sign_tensorPowerVec_mulVec_ket`, `tensorPowerMatrix_mulVec_asymState`, `tensorPowerUnitary_asymState` |
| §4 Basis independence & uniqueness of `|ASYM⟩` | `Papers/arxiv_2504_07497/AntisymmetricState.lean` | `asymStateOfBasis`, `asymStateOfBasis_eq_det_smul`, `asymStateOfBasis_projector_eq`, `IsCompletelyAntisymmetric`, `eq_smul_asymState_of_isCompletelyAntisymmetric` |
| §2 Eq. (1) | `Papers/arxiv_2504_07497/QDEAlgorithm.lean` | `norm_det_unitary`, `detPhase`, `det_eq_exp_I_mul_detPhase` |
| §2 Table 1 & Figure 1, §4 | `Papers/arxiv_2504_07497/QDEAlgorithm.lean` | `bitStringEquivZMod`, `qft_ket_zero_eq_hadamardTransform`, `controlledPow_eq_list_prod_singleBitControlled`, `controlledPow_tensorPower_eq_prod_qudit`, `qpeUnitary_apply_eigenstate`, `qdeAfterQFT_eq`, `qdeAfterAsym_eq`, `qdeAfterCtrlU_eq`, `qdeFinalState_eq`, `qdeFinalState_eq_qpeUnitary`, `measure_map_fst_qdeFinalState`, `postMeasure_qdeFinalState` |
| §2 `t`-bit phase estimation accuracy | `Papers/arxiv_2504_07497/QDEAccuracy.lean` | `qdeMeasureProb_eq_one_of_exact_phase`, `norm_qpeRegisterState_eq_sin_div`, `qdeMeasureProb_nearest_ge_four_div_pi_sq`, `qdeMeasureProb_le_inv_four_sq`, `qdeMeasureProb_close_ge`, `phaseGateUnitary_qde_witness` |
| §5, Table & Figure 2 | `Papers/arxiv_2504_07497/OrthogonalSign.lean` | `det_orthogonal_eq_one_or_neg_one`, `joined_one_iff_det_eq_one`, `exists_reflection_mul_joined_one`, `orthogonalToUnitary`, `qft_two_apply`, `orthogonalQDE_afterAsym`, `orthogonalQDE_afterCtrlO`, `orthogonalQDE_finalState`, `orthogonalQDE_deterministic`, `orthogonalQDE_prob_zero_eq_one_iff`, `orthogonalQDE_prob_one_eq_one_iff` |
| §3, §5, §6.1, §6.3 | `Papers/arxiv_2504_07497/Complexity.lean` | `orthonormCircuit`, `orthonormCircuit_run`, `orthonormCircuit_length`, `orthonormCircuit_disjointWires`, `sum_log_eq_log_factorial`, `log_factorial_isBigO_mul_log_div_exp`, `qftZeroCircuit`, `qftZeroCircuit_run`, `qftZeroCircuit_length`, `qftZeroCircuit_disjointWires`, `qftCircuit`, `qftInvCircuit`, `qftCircuit_run_ket`, `qftInvCircuit_run_ket`, `qftInvCircuit_length`, `qftInvCircuit_length_isBigO_sq`, `qdeControlledUCount`, `qdeTotalOps_bound`, `orthogonalQDE_ops_bound`, `eigenvalueQPE_vs_qde_comparison`, `qdeParallelDepth_bound` |
| §7, Eqs. (6)–(8) (Halmos block-encoding & uncontrolled decay) | `Papers/arxiv_2504_07497/Contractions.lean` | `IsContraction`, `IsContraction.tensorPower`, `IsContraction.norm_det_le_one`, `halmosMatrix`, `halmosMatrix_mem_unitaryGroup`, `halmosUnitary_apply_zero`, `halmosUnitary_tensorPower_asymState`, `halmosUnitary_tensorPower_prob_zero`, `halmosUnitary_tensorPower_postMeasure_zero`, `halmosTensorPower_allZero_and_allOne_branches`, `prod_uncontrolled_prob_zero`, `tendsto_prod_uncontrolled_prob_zero`, `counterexample_eq_UA_action_norm` |
| §7, Figure 3 & Eq. (8) (controlled contraction circuit & balanced repair) | `Papers/arxiv_2504_07497/ContractionCircuit.lean` | `controlledBranchUnitary`, `fig3FinalState`, `fig3_prob_all_zero`, `balancedFig3FinalState`, `balancedFig3_prob_and_postSelect`, `counterexample_fig3_prob_and_phase` |

## Formalization Notes

1. **Single-ancilla vs. $N$-ancilla coefficient in Eq. (7) (§7, `arXiv:2504.07497v2`)**:
   In Section 7, the text introduces the Halmos unitary block-encoding $U(A)$ using one ancilla
   qubit (Eq. (6)) and writes in Eq. (7):
   $$U(A)|\mathrm{ASYM}\rangle \otimes |0\rangle = \det(A)|\mathrm{ASYM}\rangle \otimes |0\rangle
     + \det(1 - A^\dagger A)^{1/2} |\mathrm{ASYM}\rangle \otimes |1\rangle.$$
   Because $A$ is $N \times N$ while $|\mathrm{ASYM}\rangle \in (\mathbb{C}^N)^{\otimes N}$,
   there are two distinct unitary liftings:
   - Applying the single-ancilla Halmos dilation $U(A^{\otimes N})$ to $|\mathrm{ASYM}\rangle \otimes |0\rangle$
     yields $\det(A)|\mathrm{ASYM}\rangle \otimes |0\rangle + \sqrt{1 - |\det(A)|^2}\,|\mathrm{ASYM}\rangle \otimes |1\rangle$
     (`halmosUnitary_tensorPower_asymState`), with exact ancilla-zero probability $P_0 = |\det(A)|^2$
     (`halmosUnitary_tensorPower_prob_zero`) and normalized post-measurement state
     $(\det(A)/|\det(A)|)|\mathrm{ASYM}\rangle$ for $\det(A) \ne 0$
     (`halmosUnitary_tensorPower_postMeasure_zero`).
   - Applying the $N$-ancilla tensor power $U(A)^{\otimes N}$ to $|\mathrm{ASYM}\rangle \otimes |0\rangle^{\otimes N}$
     yields $\det(A)|\mathrm{ASYM}\rangle$ on the $|0\rangle^{\otimes N}$ branch and
     $\det((I - A^\dagger A)^{1/2})|\mathrm{ASYM}\rangle$ on the $|1\rangle^{\otimes N}$ branch
     (`halmosTensorPower_allZero_and_allOne_branches`), together with $2^N - 2$ mixed ancilla branches
     for $N \ge 2$.
   - The literal two-term RHS of Eq. (7) coincides with both liftings when $N = 1$, but for $N \ge 2$
     it does not preserve norm in general: for the invertible contraction $A = \frac{1}{2} I_2$,
     $|\det(A)|^2 + |\det((I - A^\dagger A)^{1/2})|^2 = \frac{1}{16} + \frac{9}{16} = \frac{5}{8} \ne 1$
     (`Papers.arxiv_2504_07497.counterexample_eq_UA_action_norm`).

2. **Controlled post-selection in Figure 3 and Eq. (8) (§7, `arXiv:2504.07497v2`)**:
   Eq. (8) computes the product of uncontrolled ancilla-zero
   probabilities $\prod_{m=0}^{t-1} P_0(A^{2^m}) = \prod_{m=0}^{t-1} |\det(A^{2^m})|^2 = |\det(A)|^{2(2^t - 1)}$
   (`prod_uncontrolled_prob_zero`, decaying to $0$ exponentially in $t$ when $|\det(A)| < 1$,
   `tendsto_prod_uncontrolled_prob_zero`).
   In the controlled circuit drawn in Figure 3, however, when control qubit $m$
   of Register 1 is $|0\rangle$, the controlled block-encoding is not applied, leaving ancilla $m$
   in $|0\rangle$ with amplitude $1$ rather than $|\det(A^{2^m})|$. Consequently:
   - The exact probability of measuring $0, \dots, 0$ across Register 3 in the literal Figure 3
     circuit is $2^{-t} \sum_{j=0}^{2^t-1} |\det(A)|^{2j} = \prod_{m=0}^{t-1} \frac{1 + |\det(A)|^{2^{m+1}}}{2}$
     (`fig3_prob_all_zero`), and the post-selected Register-1 state before $\mathrm{QFT}^{-1}$ has
     unequal amplitudes proportional to $\det(A)^j$ (`fig3StateBeforeQFTInv_allZero_apply`).
   - For the invertible contraction $A = \mathrm{diag}(-\frac{1}{2}, \frac{1}{2})$ with $t = 1$
     (which has exact $1$-bit phase $\phi = \pi$), the literal Figure 3 ancilla-zero probability is
     $\frac{17}{32} \ne \frac{1}{16} = |\det(A)|^{2(2^1 - 1)}$, and conditional on measuring $0$ on
     the ancilla, the wrong Register-1 bit $k = 0$ retains nonzero probability $\frac{9}{34}$
     (`Papers.arxiv_2504_07497.counterexample_fig3_prob_and_phase`).
   - Balancing the $|0\rangle$-controlled branch by applying $U(|A^{2^m}|^{\otimes N})$ (where
     $|B| = (B^\dagger B)^{1/2}$ is a contraction with $\det(|B|) = |\det(B)|$) restores both
     claims simultaneously: the ancilla-zero probability across Register 3 is literally
     $|\det(A)|^{2(2^t - 1)}$, and for $\det(A) \ne 0$ the normalized post-selected Register-1 state
     is literally `qpeRegisterState t φ`, recovering exact $t$-bit QPE on the phase of $\det(A)$
     (`Papers.arxiv_2504_07497.balancedFig3_prob_and_postSelect`).

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2504_07497
lake exe axioms --module Papers.arxiv_2504_07497
```
