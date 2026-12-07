# Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks (`arXiv:2504.04023v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies discovered during the Lean 4 formalization of `main.tex` (`arXiv:2504.04023v1`, compiled lines 1–722 up to `\end{document}`), together with compiling counterexamples verified under standard Lean axioms in [MultiMachineSystems.lean](Papers/arxiv_2504_04023/MultiMachineSystems.lean) and the sharp statements proved in the formalization.

### 1. Participation Matrix Transpose Convention (Subsection II.B, `main.tex` line 306)

- **Compiled source statement**: In Subsection II.A (`main.tex` lines 275–283), the right modal matrix $V$ has right eigenvectors $v_i$ as columns, the transposed left modal matrix $W^{\mathsf{T}}$ has left eigenvectors as rows satisfying $W^{\mathsf{T}} V = I_n$, and the scalar product formula in Subsection II.B (`main.tex` line 306) writes $p_{ki} = w_{ik} v_{ki}$ where $w_{ik}$ is the $k$-th entry of the $i$-th left eigenvector (row $i$ of $W^{\mathsf{T}}$). Subsection II.B then writes the matrix expression
  $$P = V \circ W^{\mathsf{T}},$$
  where $\circ$ denotes the entrywise Hadamard product.
- **Note**: With $W^{\mathsf{T}}$ having left eigenvectors as rows and $W^{\mathsf{T}} V = I_n$, the $(k, i)$ entry of $V \circ W^{\mathsf{T}}$ is $V_{ki} (W^{\mathsf{T}})_{ki} = V_{ki} W_{ik}$ rather than $V_{ki} (W^{\mathsf{T}})_{ik} = V_{ki} W_{ki}$. Whenever $W \neq W^{\mathsf{T}}$, $V \circ W^{\mathsf{T}}$ fails participation-factor column-sum conservation $\sum_{k=1}^n p_{ki} = 1$ (and row-sum conservation $\sum_{i=1}^n p_{ki} = 1$).
- **Compiling counterexample**: `Papers.arxiv_2504_04023.errata_participationMatrix_transpose_counterexample` exhibits the $2 \times 2$ real rotation matrix $A = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ with eigenvalues $\pm i$, right modal matrix $V = \begin{bmatrix} 1 & 1 \\ -i & i \end{bmatrix}$, and left modal matrix $W = \frac{1}{2} \begin{bmatrix} 1 & 1 \\ i & -i \end{bmatrix}$ satisfying $W^{\mathsf{T}} V = I_2$, $A V = V \Lambda$, and $W^{\mathsf{T}} A = \Lambda W^{\mathsf{T}}$, and proves
  $$\sum_{k=0}^{1} (V \circ W^{\mathsf{T}})_{k,0} = \frac{1 - i}{2} \neq 1, \qquad \sum_{k=0}^{1} (V \circ W)_{k,0} = 1.$$
- **Formal repair**: `Matrix.participationMatrix V W := V ⊙ W` (`PaperLib.Optimization.Control.ModalAnalysis`) and `participationMatrixOf` (`ModalObservability.lean`) define $P = V \circ W$, yielding unconditional column-sum and row-sum conservation (`participation_col_sum_eq_one`, `participation_row_sum_eq_one`).

### 2. Unguarded Dimension Sufficiency Bounds for Nonsingularity of $\hat{V}$ (Subsections IV.A–IV.B, `main.tex` lines 397 and 416)

- **Compiled source statements**:
  - Subsection IV.A (`main.tex` line 397): *"We assume that the matrix $\hat{\mathbf{V}}$ constructed in Step (5) is invertible. If not, additional steps must be taken to guarantee invertibility. We refer the reader to [al2022observability] for details on this. If $m+2\leq q$, then according to [al2022observability], Algorithm 1 is guaranteed to find the desired $\mathbf{F}$ to block participation."*
  - Subsection IV.B (`main.tex` line 416): *"As before, we assume that the matrix $\hat{\mathbf{V}}$ constructed in Step (5) is invertible. If not, additional steps must be taken to guarantee invertibility (see [al2022observability]). Using the arguments in [al2022observability], we can show that if $\mathrm{rank}(\mathbf{C})+2\leq q$, then Algorithm 2 is guaranteed to find the desired $\mathbf{F}$ to block observability."*
- **Note**: The inequalities $m + 2 \le q$ and $\mathrm{rank}(\mathbf{C}) + 2 \le q$ imply that the constrained assignable eigenvector kernel has complex dimension at least $2$ (`alg1_two_le_finrank_ker_rowSelect`, `alg2_exists_ker_bases_M1_M3`). By themselves, however, they do not guarantee that the admissible assignable subspace $\mathcal{S} \subseteq \mathbb{C}^n$ avoids containment in the span $\mathcal{W}_{-ij} = \mathrm{span}\{v_k : k \notin \{i, j\}\}$ of the unperturbed eigenvectors. Whenever $\mathcal{S} \subseteq \mathcal{W}_{-ij}$, every candidate Step 5 matrix $\hat{\mathbf{V}}$ satisfies $\det(\hat{\mathbf{V}}) = 0$, even under complete Kalman controllability, injective input matrix $\mathbf{B}$, and pairwise distinct open-loop eigenvalues.
- **Compiling counterexample**: `Papers.arxiv_2504_04023.errata_alg1_and_alg2_dimension_counterexample` constructs `errataCounterPlant` ($n = 4$, $q = 3$, $p = 1$) with
  $$\mathbf{A} = \begin{bmatrix} 0 & -1 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 2 \end{bmatrix}, \qquad \mathbf{B} = \begin{bmatrix} 0 & 0 & 0 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{bmatrix}, \qquad \mathbf{C} = \begin{bmatrix} 1 & 0 & 0 & 0 \end{bmatrix}.$$
  It verifies that $(\mathbf{A}, \mathbf{B})$ is Kalman controllable, $\mathbf{B}$ is injective, $\mathbf{A}$ has four pairwise distinct eigenvalues $(i, -i, 1, 2)$ with invertible `errataRightModal`, $1 + 2 \le 3$ (blocking state $0$ via Algorithm 1), and $\mathrm{rank}(\mathbf{C}) + 2 \le 3$ (Algorithm 2), yet every assignable pair $(\hat{v}, \hat{z})$ at mode $\lambda_0 = i$ satisfying $\hat{v}_0 = 0$ or $\mathbf{C}\hat{v} = 0$ forces $\hat{v}_1 = 0$, implies $\hat{v} \in \mathcal{W}_{-01}$, and forces $\det(\hat{\mathbf{V}}) = 0$.
- **Formal repair**: The formalization proves the sharp necessary and sufficient condition—**quotient transversality** $\mathcal{S} \sqcup \mathcal{W}_{-ij} = \mathbb{C}^n$ (`Matrix.exists_isUnit_det_replacePairCols_iff_sup_eq_top` in `PaperLib.Optimization.Control.QuotientTransversality`, specialized to `alg1_exists_gain_of_transverse` in [ParticipationBlocking.lean](Papers/arxiv_2504_04023/ParticipationBlocking.lean) and `alg2_exists_gain_of_transverse` in [ObservabilityBlocking.lean](Papers/arxiv_2504_04023/ObservabilityBlocking.lean))—alongside the singularity obstruction theorems (`alg1_det_eq_zero_of_le_unperturbedSpan` and `alg2_det_eq_zero_of_le_unperturbedSpan`).

## Source & Attribution

- **Title**: *Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks*
- **Author(s)**: Rajasekhar Anguluri, Abdullah Al Maruf
- **Copyright**: Copyright © 2025 Rajasekhar Anguluri, Abdullah Al Maruf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04023 (`arXiv:2504.04023`, formalized from `arXiv:2504.04023v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository provides a complete Lean 4 formalization of every mathematical definition, small-signal differential-algebraic linearization, modal participation and Popov–Belevitch–Hautus (PBH) observability theorem, surgical eigenstructure assignment algorithm (`Algorithm 1` and `Algorithm 2`), multi-mode iteration argument, and power-network structural theorem compiled in `main.tex` (lines 1–722, up to `\end{document}`) of `arXiv:2504.04023v1`.

- **Simulation plots & external numeric tables**: The paper's case studies (`Section V`, Figs. 1–3) present numerical simulation plots referencing external PST/MATLAB parameter tables not embedded in `main.tex`. Rather than hardcoding unverified external numbers, the formalization proves the exact algebraic and control-theoretic structural laws for both systems (12-state Heffron–Phillips and 160-state 16-machine models) and proves concrete, non-degenerate coupled witnesses matching the full 12-state (3-machine, 3-input, 3-tie-line) and 160-state (16-machine, 16-input) dimensions (`heffronPhillipsWitness_jointly_valid`, `exists_sixteenMachine_blocking_witness`).
- **Source discrepancies repaired**: Two statements in `arXiv:2504.04023v1` require mathematical qualification—the transpose typo $P = V \circ W^{\mathsf{T}}$ in Subsection II.B (`main.tex` line 306) and the unguarded dimension sufficiency bounds $m + 2 \le q$ and $\mathrm{rank}(\mathbf{C}) + 2 \le q$ in Subsections IV.A–IV.B (`main.tex` lines 397 and 416). Both are documented with compiling counterexamples and sharp quotient-transversality repairs in `## Formalization Notes`.

## Module Architecture

### Paper Modules (`Papers/arxiv-2504.04023/`)

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv-2504.04023.lean](Papers/arxiv_2504_04023/) | Top-level umbrella | Re-exports all seven paper modules |
| [SmallSignalDAE.lean](Papers/arxiv_2504_04023/SmallSignalDAE.lean) | Sec. II (`eq: DAE1`–`eq: linear systems`), Sec. III feedback | `SmallSignalPlant`, `closedLoop`, `daeLinearizedPlant`, `dae_operating_point_linearization_matrix`, `exists_nonlinear_dae_linearization_witness` |
| [ModalObservability.lean](Papers/arxiv_2504_04023/ModalObservability.lean) | Subsecs. II.A–II.C (modal coordinates, participation, tie-line PBH observability) | `modalVariables`, `plant_modalStateODE_exp_solution`, `modeParticipation`, `participation_col_sum_eq_one`, `participation_redistribution_of_blocked`, `modeObservabilityMatrix`, `mode_unobservable_iff_pbhRank_lt` |
| [ParticipationBlocking.lean](Papers/arxiv_2504_04023/ParticipationBlocking.lean) | Sec. III, Subsec. IV.A (`Algorithm 1`), Sec. V.A line 498 | `assignabilityPencil`, `surgicalRightModal`, `surgicalRealGain`, `alg1_closedLoop_eigenstructure`, `alg1_blocks_participation`, `alg1_participation_redistribution`, `alg1_leftModal_col_eq_iff`, `alg1_exists_gain_of_transverse`, `alg1_det_eq_zero_of_le_unperturbedSpan` |
| [ObservabilityBlocking.lean](Papers/arxiv_2504_04023/ObservabilityBlocking.lean) | Sec. III, Subsec. IV.B (`Algorithm 2` & iterated blocking, line 419) | `obsKernelAugmented`, `alg2_blocks_observability`, `alg2_blocks_plant_observability`, `alg2_exists_ker_bases_M1_M3`, `alg2_exists_gain_of_transverse`, `multiMode_iterated_assignment` |
| [HeffronPhillips.lean](Papers/arxiv_2504_04023/HeffronPhillips.lean) | Subsec. V.A (`Case 1: 3 machine, 9 bus`, lines 425–484) | `heffronPhillipsStateEquiv`, `heffronPhillipsA`, `heffronPhillipsB`, `tieLineIncidence3`, `heffronPhillipsTieLineC`, `heffronPhillipsPlant`, `tieLineIncidence3_rank_eq_two`, `heffronPhillips_coupled_angle_speed_blocking` |
| [HeffronPhillipsSynthesis.lean](Papers/arxiv_2504_04023/HeffronPhillipsSynthesis.lean) | Subsec. V.A (`Figs. 1–2`, spillover line 498) | `heffronPhillipsWitnessPlant`, `heffronPhillipsWitness_jointly_valid` |
| [MultiMachineSystems.lean](Papers/arxiv_2504_04023/MultiMachineSystems.lean) | Subsec. V.B (`Case 2: 16 machine, 68 bus`, lines 512–536) & Sec. II.B/IV formalization notes | `sixteenMachineStateEquiv`, `generatorStateBlock`, `sixteenMachine_generator_blocking_redistribution`, `exists_sixteenMachine_blocking_witness`, `errata_participationMatrix_transpose_counterexample`, `errata_alg1_and_alg2_dimension_counterexample` |

### Shared Control-Theory Library Leaves (`PaperLib.Optimization.Control`)

- `PaperLib.Optimization.Control.ModalAnalysis`: biorthogonal `Matrix.ModalDecomposition`, continuous-time exponential modal decoupling, Hadamard participation matrix `Matrix.participationMatrix` (`sum_participationFactor_col`, `sum_participationFactor_row`), modal observability matrix `Matrix.modalObservabilityMatrix`, PBH rank equivalence (`Matrix.exists_eigenvector_unobservable_iff_rank_lt`), and inclusion in `Matrix.unobservableSubmodule`.
- `PaperLib.Optimization.Control.EigenstructureAssignment`: Rosenbrock controllability pencil `Matrix.ctrlPencil`, full row rank from Kalman controllability, distinct-mode nonsingularity (`Matrix.ModalDecomposition.ofDistinctModes`), parametric gain $F = Z\widehat{V}^{-1}$ (`Matrix.feedbackGainOfAssign`), conjugate-pair real feedback synthesis (`Matrix.conjugatePairAssign_realFeedback`), and left-modal invariance/perturbation characterization (`Matrix.replacePairCols_inv_transpose_col_eq_iff`).
- `PaperLib.Optimization.Control.QuotientTransversality`: subspace nullity bounds (`Matrix.two_le_finrank_ker_of_add_two_le`), unperturbed column span `Matrix.unperturbedSpan` and two-dimensional quotient structure, and exact quotient-transversality equivalence (`Matrix.exists_isUnit_det_replacePairCols_iff_sup_eq_top`) together with singularity obstruction (`Matrix.det_replacePairCols_eq_zero_of_le_unperturbedSpan`).
