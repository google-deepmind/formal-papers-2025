# Lyapunov-like Stability Inequality with an Asymmetric Matrix (`arXiv:2502.11556v7`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the statement discrepancies and technical formalization notes identified in Avinash Kumar, *"Lyapunov-like Stability Inequality with an Asymmetric Matrix and application to Suboptimal Linear Quadratic Control"* (`arXiv:2502.11556v7`, compiled source `v5.tex`), together with compiling Lean 4 counterexamples and amended statements in [`SuboptimalLQR.lean`](Papers/arxiv_2502_11556/SuboptimalLQR.lean).

---

### 1. Cost Lyapunov Matrix Positive Definiteness (Lemma 2)

- **Source location**: Section 3.2, Lemma 2, Eq. (12).
- **Note**: Under the standing LQR assumptions $Q \succeq \mathbf{0}$ and $R \succ \mathbf{0}$ from the Infinite-Horizon LQR formulation (IHLQR 1, Section 2.2), Lemma 2 assumes only that $A - B R^{-1} B^T P$ is Hurwitz and concludes that $J = \mathbf{x}_0^T Z \mathbf{x}_0$ where $Z \succ \mathbf{0}$ (strictly positive definite) is the unique solution of
  $$A^T Z + Z A + Q - P^T B R^{-1} B^T Z - Z B R^{-1} B^T P + P^T B R^{-1} B^T P = \mathbf{0}.$$
  Because $Q + P^T B R^{-1} B^T P$ is in general only positive semidefinite rather than strictly positive definite, $Z$ is guaranteed to be symmetric positive semidefinite ($Z \succeq \mathbf{0}$), not strictly positive definite ($Z \succ \mathbf{0}$), even when $(A, B)$ is controllable and $P \succ \mathbf{0}$. (In addition, the displayed intermediate Lyapunov equation in the proof of Lemma 2 omits the $+Q$ term before substituting into Eq. (12).)
- **Compiling Lean counterexample**: `Papers.arxiv_2502_11556.lem_cost_lti_not_posDef_counterexample` in [`SuboptimalLQR.lean`](Papers/arxiv_2502_11556/SuboptimalLQR.lean) constructs the controllable single-input system on $\mathbb{R}^2$:
  $$A = \begin{bmatrix} -1 & 1 \\ 0 & -1 \end{bmatrix}, \quad B = \begin{bmatrix} 1 \\ 1 \end{bmatrix}, \quad Q = \mathbf{0}_{2 \times 2} \succeq \mathbf{0}, \quad R = [1] \succ \mathbf{0}, \quad P = \begin{bmatrix} 1 & -1 \\ -1 & 2 \end{bmatrix} \succ \mathbf{0}.$$
  Here $(A, B)$ is controllable, $A - B R^{-1} B^T P = \operatorname{diag}(-1, -2)$ is Hurwitz stable, and the unique cost Lyapunov solution is $Z = \operatorname{diag}(0, 1/4)$, which satisfies $Z \succeq \mathbf{0}$ (`Z.PosSemidef`) but fails strict positive definiteness (`¬ Z.PosDef`), yielding $J = 0$ at $\mathbf{x}_0 = [1, 0]^T \neq \mathbf{0}$.
- **Amended Lean statements**:
  - `Papers.arxiv_2502_11556.existsUnique_costLyapunov_and_lqrCost_eq` proves existence, uniqueness, positive semidefiniteness (`Z.PosSemidef`), stage-cost integrability, and $J = \mathbf{x}_0^T Z \mathbf{x}_0$ under the exact standing assumptions $Q \succeq \mathbf{0}$, $R \succ \mathbf{0}$, and Hurwitz stability of $A - B R^{-1} B^T P$.
  - `Papers.arxiv_2502_11556.posDef_costLyapunov_of_isObservable` and `Papers.arxiv_2502_11556.posDef_costLyapunov_of_posDef` prove strict positive definiteness (`Z.PosDef`) when the pair $(A - B R^{-1} B^T P, Q + P^T B R^{-1} B^T P)$ is observable or $Q \succ \mathbf{0}$.

---

### 2. Zero-Diagonal Real-Spectrum Block LMI (Section 4, Eq. (16))

- **Source location**: Section 4, Eq. (16).
- **Note**: To enforce symmetry/real spectrum of $A - B R^{-1} B^T P$ for $P = Y X^{-1}$ ($X \succ \mathbf{0}$), Eq. (16) imposes the strict block matrix inequality
  $$-\begin{bmatrix} \mathbf{0} & M \\ M^T & \mathbf{0} \end{bmatrix} \succ \mathbf{0}, \qquad M := A X - X A^T - B R^{-1} B^T Y + Y^T B R^{-1} B^T.$$
  Because both diagonal blocks are identically $\mathbf{0}$, every principal diagonal entry vanishes; hence $-\begin{bmatrix} \mathbf{0} & M \\ M^T & \mathbf{0} \end{bmatrix}$ is never strictly positive definite on any nonempty index set ($n \ge 1$), even when $M = \mathbf{0}$. Furthermore, replacing $\succ \mathbf{0}$ with the non-strict inequality $\succeq \mathbf{0}$ is equivalent to $M = \mathbf{0}$, which makes $(A - B R^{-1} B^T P) X$ symmetric and guarantees that all eigenvalues of $A - B R^{-1} B^T P$ are real, but does not imply that $A - B R^{-1} B^T P$ itself is symmetric unless $X$ is scalar ($X = c I_{n \times n}$ with $c > 0$, as chosen in Example 2) or otherwise commutes with $A - B R^{-1} B^T P$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2502_11556.not_posDef_neg_realSpectrumLMIBlock` in [`SuboptimalLQR.lean`](Papers/arxiv_2502_11556/SuboptimalLQR.lean) proves `¬ (-realSpectrumLMIBlock M).PosDef` for every `M : Matrix ι ι ℝ` whenever `Nonempty ι`.
  - `Papers.arxiv_2502_11556.not_isSymm_closedLoop_of_commutator_eq_zero_counterexample` in [`SuboptimalLQR.lean`](Papers/arxiv_2502_11556/SuboptimalLQR.lean) exhibits $A = \begin{bmatrix} 0 & 1 \\ 2 & 0 \end{bmatrix}$, $B = \mathbf{0}_{2 \times 2}$, $R = I_2 \succ \mathbf{0}$, $X = \operatorname{diag}(1, 2) \succ \mathbf{0}$, and $Y = \mathbf{0}_{2 \times 2}$, for which $M = \mathbf{0}$ and `(-realSpectrumLMIBlock M).PosSemidef` hold, yet $A - B R^{-1} B^T P = A$ is not symmetric.
- **Amended Lean statements**:
  - `Papers.arxiv_2502_11556.posSemidef_neg_realSpectrumLMIBlock_iff` proves `(-realSpectrumLMIBlock M).PosSemidef ↔ M = 0`.
  - `Papers.arxiv_2502_11556.isSymm_closedLoop_mul_iff_commutator_eq_zero` and `Papers.arxiv_2502_11556.isSymm_closedLoop_mul_iff_nonpos_realSpectrumLMIBlock` prove that symmetry of $(A - B R^{-1} B^T P) X$ is equivalent to $M = \mathbf{0}$ (and to `(-realSpectrumLMIBlock M).PosSemidef`), while `Papers.arxiv_2502_11556.forall_eigenvalue_im_eq_zero_of_commutator_eq_zero` proves that every complex eigenvalue of $A - B R^{-1} B^T P$ has zero imaginary part whenever $R = R^T$, $X \succ \mathbf{0}$, and $M = \mathbf{0}$.
  - `Papers.arxiv_2502_11556.isSymm_closedLoop_iff_commutator_eq_zero_of_smul_one` and `Papers.arxiv_2502_11556.isSymm_closedLoop_iff_nonpos_realSpectrumLMIBlock_of_smul_one` prove that when $X = c I$ ($c > 0$), $M = \mathbf{0}$ (and `(-realSpectrumLMIBlock M).PosSemidef`) is equivalent to symmetry of $A - B R^{-1} B^T P$.

---

### 3. Additional Technical Notes

1. **Nonzero initial state condition in Theorem 3 (Section 3.2)**:
   In Theorem 3, the upper bound is $\bar{\gamma}(\mathbf{x}_0) = \operatorname{tr}(P - \underline{P} + \hat{P})\,\mathbf{x}_0^T \mathbf{x}_0$. At $\mathbf{x}_0 = \mathbf{0}$, both $J$ and $\bar{\gamma}(\mathbf{0})$ equal $0$, so strict inequality $J < \bar{\gamma}(\mathbf{x}_0)$ requires $\mathbf{x}_0 \neq \mathbf{0}$. In [`SuboptimalLQR.lean`](Papers/arxiv_2502_11556/SuboptimalLQR.lean), `Papers.arxiv_2502_11556.quantification_of_suboptimality` proves strict `IsGammaSuboptimalLQR` for every $\mathbf{x}_0 \neq \mathbf{0}$, `Papers.arxiv_2502_11556.quantification_of_suboptimality_le` proves non-strict $J \le \bar{\gamma}(\mathbf{x}_0)$ for all $\mathbf{x}_0$ including $\mathbf{x}_0 = \mathbf{0}$, and `Papers.arxiv_2502_11556.suboptimalLQR_ball_bound` formalizes Remark 5, where strict $J < \alpha\,\operatorname{tr}(P - \underline{P} + \hat{P})$ holds on the entire Euclidean ball $\mathbf{x}_0^T \mathbf{x}_0 < \alpha$ ($\alpha > 0$), including $\mathbf{x}_0 = \mathbf{0}$. Also, in the proof of Theorem 3, $A^T Y X^{-1} Y^T A = (Y^T A)^T X^{-1} (Y^T A)$ is positive semidefinite rather than strictly positive definite when $A$ is singular; since $X^{-1} \succ \mathbf{0}$ is already kept separately in the Schur complement, positive semidefiniteness of $(Y^T A)^T X^{-1} (Y^T A)$ suffices (`Papers.arxiv_2502_11556.suboptimalLMIBlock_schur_posDef`).
2. **Numerical precision and omitted $W$ display in Section 4 (Examples 1 and 2, Eq. (19))**:
   In Eq. (19), the slack matrix $W$ is omitted from the printed equation display, and the numerical matrices reported in Examples 1 and 2 are rounded to four decimal places. In [`Examples.lean`](Papers/arxiv_2502_11556/Examples.lean), `ex1_suboptimal_solution` and `ex2_suboptimal_consensus` establish all equalities, strict LMI inequalities, closed-loop Lyapunov equations, $\gamma$-suboptimality bounds, and asymptotic state agreement on exact rational witnesses, while `ex1_paper_numerical_lmis` and `ex2_paper_numerical_lmis` independently prove strict positive definiteness and closed-loop Hurwitz stability for the printed 4-decimal matrices (recovering $W$ in Example 2 from the reported $\hat{P}$ via $(A - B R^{-1} B^T P)\hat{P} + \hat{P}^T(A - B R^{-1} B^T P) + W = \mathbf{0}$).

## Source & Attribution

- **Title**: *Lyapunov-like Stability Inequality with an Asymmetric Matrix and Application to Suboptimal LQ Control Design* (LaTeX source title: *Lyapunov-like Stability Inequality with an Asymmetric Matrix and application to Suboptimal Linear Quadratic Control*)
- **Author(s)**: Avinash Kumar
- **Copyright**: Copyright © 2025 Avinash Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11556 (`arXiv:2502.11556v7`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 (`v4.36.0`, `module` system) formalization of Avinash Kumar's preprint `arXiv:2502.11556v7` (`v5.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions. All paper-specific definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2502_11556`.

Every formalizable definition, proposition, lemma, theorem, remark, and numerical example across Sections 1–4 of `v5.tex` is formalized in full (Section 5 is a brief narrative conclusion). In accordance with mathematical rigor, statement discrepancies and boundary clarifications in the source preprint are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`:

1. **Cost Lyapunov matrix definiteness (Lemma 2)**: Under the standing assumptions $Q \succeq \mathbf{0}$ and $R \succ \mathbf{0}$, when $A - B R^{-1} B^T P$ is Hurwitz, the unique solution $Z$ of the closed-loop cost Lyapunov equation is positive semidefinite ($Z \succeq \mathbf{0}$) in general—and can fail to be strictly positive definite when $Q = \mathbf{0}$ even for controllable $(A, B)$ and $P \succ \mathbf{0}$—while becoming strictly positive definite ($Z \succ \mathbf{0}$) when $(A - B R^{-1} B^T P, Q + P^T B R^{-1} B^T P)$ is observable or $Q \succ \mathbf{0}$.
2. **Real-spectrum commutator LMI (Eq. (16) in Section 4)**: The strict block inequality $-\begin{bmatrix} \mathbf{0} & M \\ M^T & \mathbf{0} \end{bmatrix} \succ \mathbf{0}$ (where $M = A X - X A^T - B R^{-1} B^T Y + Y^T B R^{-1} B^T$) is infeasible for every $M$ on $n \ge 1$ because its diagonal blocks vanish identically. The non-strict LMI $-\begin{bmatrix} \mathbf{0} & M \\ M^T & \mathbf{0} \end{bmatrix} \succeq \mathbf{0}$ is equivalent to $M = \mathbf{0}$, which guarantees symmetry of $(A - B R^{-1} B^T P) X$ and purely real eigenvalues of $A - B R^{-1} B^T P$ (and guarantees symmetry of $A - B R^{-1} B^T P$ when $X = c I$ with $c > 0$, though not for general non-scalar $X \succ \mathbf{0}$).
3. **Initial condition at the origin and consensus communication graph**: In Theorem 3, strict cost suboptimality $J < \bar{\gamma}(\mathbf{x}_0) = \operatorname{tr}(P - \underline{P} + \hat{P})\,\mathbf{x}_0^T \mathbf{x}_0$ holds for every nonzero initial state $\mathbf{x}_0 \neq \mathbf{0}$ (with non-strict $J \le \bar{\gamma}(\mathbf{x}_0)$ at $\mathbf{x}_0 = \mathbf{0}$), and Remark 5 establishes strict $J < \alpha\,\operatorname{tr}(P - \underline{P} + \hat{P})$ on the full Euclidean ball $\mathbf{x}_0^T \mathbf{x}_0 < \alpha$ ($\alpha > 0$), including $\mathbf{x}_0 = \mathbf{0}$. In Example 2, the interaction graph (Figure 1) is specified algebraically in `v5.tex` by the sparsity constraints in Eqs. (17)–(18).

## Module Breakdown & Source Correspondence

| Module / File | Source Correspondence (`v5.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv_2502_11556.lean`](Papers/arxiv_2502_11556/) | Root export umbrella | Public re-export of all four submodules |
| [`Preliminaries.lean`](Papers/arxiv_2502_11556/Preliminaries.lean) | Section 1 (The Symmetry Assumption), Section 2 (Theorem 1, Infinite-Horizon LQR formulation IHLQR 1, Problem 1, Theorem 2) | `posDef_fromBlocks₂₂`, `symmPart`, `dotProduct_mulVec_symmPart`, `posDef_iff_symm_and_forall_pos`, `autonomousTrajectory`, `lyapunov_iff_isHurwitzStable`, `lqrStageCost`, `lqrCost`, `ihlqr_optimal_of_isStabilizingCARE`, `IsGammaSuboptimalLQR`, `gammaSuboptimalLQR_of_riccatiInequality` |
| [`AsymmetricLyapunov.lean`](Papers/arxiv_2502_11556/AsymmetricLyapunov.lean) | Section 2.2 (Eq. (LSI)), Section 3.1 (Proposition 1, Lemma 1), Section 3.2 (Proposition 2) | `SatisfiesLSI`, `isSymm_mul_add_transpose_mul`, `satisfiesLSI_iff_lyapunov_of_isSymm`, `re_eigenvalue_pos_of_satisfiesLSI`, `isHurwitzStable_neg_of_satisfiesLSI`, `forall_charpoly_root_re_pos_of_satisfiesLSI`, `trace_pos_of_satisfiesLSI`, `satisfiesLSI_add_of_lsi_sub`, `trace_pos_add_of_lsi_sub`, `isHurwitzStable_closedLoop_of_lmi`, `lsiAsymmetricWitnessP`, `lsi_sharpness_not_neg_posDef` |
| [`SuboptimalLQR.lean`](Papers/arxiv_2502_11556/SuboptimalLQR.lean) | Section 3.2 (Lemma 2, Theorem 3, Remark 4, Remark 5), Section 4 (Eq. (16)) | `closedLoopLyapunov_eq_costLyapunov`, `costLyapunovMatrix`, `existsUnique_costLyapunov_and_lqrCost_eq`, `posDef_costLyapunov_of_isObservable`, `lem_cost_lti_not_posDef_counterexample`, `suboptimalLMIBlock`, `suboptimalCostBound`, `quantification_of_suboptimality`, `suboptimalLQR_ball_bound`, `realSpectrumLMIBlock`, `not_posDef_neg_realSpectrumLMIBlock`, `posSemidef_neg_realSpectrumLMIBlock_iff`, `forall_eigenvalue_im_eq_zero_of_commutator_eq_zero`, `not_isSymm_closedLoop_of_commutator_eq_zero_counterexample` |
| [`Examples.lean`](Papers/arxiv_2502_11556/Examples.lean) | Section 3.2 (Remark 4), Section 4 (Example 1, Example 2, Eqs. (17)–(19)) | `ex1A`..`ex1PHat`, `ex1_not_isHurwitzStable`, `ex1_not_isSymm`, `ex1_isControllable`, `ex1_not_isSymm_P`, `ex1_suboptimal_solution`, `ex1_paper_numerical_lmis`, `consensusErrorVec`, `ex2_error_dynamics`, `consensus_stateAgreement_of_tendsto_error_zero`, `HasConsensusGainPattern`, `HasConsensusDesignPattern`, `consensusGainPattern_iff_designPattern`, `not_isHurwitzStable_of_isSymm_of_consensusDesignPattern`, `ex2_suboptimal_consensus`, `ex2_paper_numerical_lmis` |
