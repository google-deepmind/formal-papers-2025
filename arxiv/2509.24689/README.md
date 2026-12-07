# $\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak Computation Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Assalé Adjé, *"$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak Computation Problems"* (`arXiv:2509.24689`), from `lyapunovworkarxiv.tex`.

## Source & Attribution

- **Title**: *$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak Computation Problems*
- **Author(s)**: Assalé Adjé
- **Copyright**: Copyright © 2025 Assalé Adjé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.24689 (`arXiv:2509.24689v1`); arXiv math.OC (2025-09-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, assumptions, lemmas, propositions, theorems, corollaries, Algorithm 1 termination and correctness properties, remarks, planar running-example derivations, and numerical applications in `lyapunovworkarxiv.tex` (`arXiv:2509.24689`) are formalized in `Papers/arxiv_2509_24689/` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom axioms.

Seven discrepancies identified in `lyapunovworkarxiv.tex` are documented with explicit compiling counterexamples on `EuclideanSpace ℝ (Fin 2)` in [`Errata.lean`](Papers/arxiv_2509_24689/Errata.lean) and [Formalization Notes](#formalization-notes), alongside their repaired formulations in [`PaperLib/Dynamics/DiscreteStability/SontagLemma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DiscreteStability/SontagLemma.lean), [`LyapunovApproach.lean`](Papers/arxiv_2509_24689/LyapunovApproach.lean), [`RunningExampleTheory.lean`](Papers/arxiv_2509_24689/RunningExampleTheory.lean), and [`RunningExampleNumericalKL.lean`](Papers/arxiv_2509_24689/RunningExampleNumericalKL.lean).

## Canonical Shared Carriers and Reusable Library Additions

- **Finite-dimensional Euclidean state space**: `EuclideanSpace ℝ (Fin d)` (planar running example `EuclideanSpace ℝ (Fin 2)`).
- **Comparison and stability foundations**:
  - `ODE.IsClassK`, `ODE.IsClassKInf`, `ODE.IsClassKL` (`PaperLib/Analysis/ODE/ControlBarrier.lean`)
  - `ODE.classKInterval`, `ODE.IsClassKOn` (`PaperLib/Analysis/ODE/OptimalDecayBarrier.lean`)
  - `ODE.IsClassL`, `ODE.isClassL_exp_neg`, `ODE.IsClassKL.exists_isClassKInf_exp_bound` (`PaperLib/Dynamics/DifferenceEquation/Comparison.lean`)
  - `Dynamics.invClassKInf` (`PaperLib/Dynamics/HybridSystem/Stability.lean`)
  - `Dynamics.IsStrictClassKL` (`PaperLib/Dynamics/DiscreteStability/InputToState.lean`)
  - [`PaperLib/Dynamics/DiscreteStability/SontagLemma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DiscreteStability/SontagLemma.lean): new paper-independent library leaf providing restricted-domain inverses (`Dynamics.invClassKOn`, `Dynamics.invClassKOn_top_eq_invClassKInf`), strict $\mathcal{KL}$ domination via Sontag's factorization (`Dynamics.isStrictClassKL_sontag`, `Dynamics.exists_isStrictClassKL_ge_of_isClassKL`), positive-definite domain sets and raw radial envelopes (`Dynamics.IsPosDefOn`, `Dynamics.posDefLowerEnvelope`, `Dynamics.posDefUpperEnvelope`), Khalil's positive-definite radial envelope sandwich theorems (`Dynamics.exists_isClassK_sandwich_of_isPosDefOn`, `Dynamics.exists_isClassKOn_sandwich_of_isPosDefOn`, `Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ`), and the planar radial-plateau witness (`Dynamics.exists_posDefEnvelope_not_strictMonoOn_fin2`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2509_24689.lean`](Papers/arxiv_2509_24689/) | Root module re-exporting all 11 paper modules |
| [`Defs.lean`](Papers/arxiv_2509_24689/Defs.lean) | DPCP formulation, sequence-maximization carriers ($\Lambda, \mathrm{Argmax}, \mathrm{R}_u^s, \Delta_u^s, \mathbf{K}_u^s, \Omega([0,1]), \Gamma, \mathcal{S}, \mathfrak{F}_u$), Algorithm 1 state machine, paper comparison classes (`IsPaperClassL`, `IsPaperClassKL`), $\mathrm{Sta}(F)$, `IsLocalLyapunov`, `posDefRatioOp`, and planar running-example definitions |
| [`SequenceMaximization.lean`](Papers/arxiv_2509_24689/SequenceMaximization.lean) | Section 2.1 DPCP shift/reduction (`dpcpOptVal_eq_seqSup`, `holdsMainAssum_of_isBounded_upperSemicontinuous`, stopping integers) and Sections 3.1.1–3.1.2 (Propositions 1–5, Theorem 1, Corollary 1) |
| [`SequenceMaximizationAlgo.lean`](Papers/arxiv_2509_24689/SequenceMaximizationAlgo.lean) | Section 3.1.3 stopping-bound properties, optimality infimum formula, and Algorithm 1 termination/stability/correctness (Propositions 6–8, Theorems 2–3, Algorithm 1) |
| [`KLApproach.lean`](Papers/arxiv_2509_24689/KLApproach.lean) | Paper-specific `IsPaperClassL` / `IsPaperClassKL` comparison-function API and Section 4.1 constructions (`kl_relaxed_construction`, Theorem 4; `kl_classical_construction`, Theorem 5; Remark 1) |
| [`LyapunovApproach.lean`](Papers/arxiv_2509_24689/LyapunovApproach.lean) | Section 5.1 local Lyapunov characterizations, ratio operator properties (Proposition 10, Corollary 2), and Section 5.2 boundedness (`IsLocalLyapunov.bddAbove_image`, Lemma 2), `directLyapunov_unconditional`/`directLyapunov` (Theorem 6, Remark 3), and `continuousLyapunov_unconditional`/`continuousLyapunov` (Theorem 7, Remark 4) |
| [`RunningExampleTheory.lean`](Papers/arxiv_2509_24689/RunningExampleTheory.lean) | Running example $\mathsf{H}, \mathfrak{f}, \mathfrak{g}, \overline{\rho}, \underline{\rho}, \mathsf{V}$ (Section 2.3), Appendix coordinate-positivity lemma (Appendix Lemma), $\mathcal{KL}$ certificate (Section 4.2.1), Lyapunov ratio $N_{\mathsf{H}}^r(\mathsf{V})$ across all four radius regimes (Example 2), and $\mathcal{KL}$ vs. Lyapunov comparison |
| [`RunningExampleNumericalKL.lean`](Papers/arxiv_2509_24689/RunningExampleNumericalKL.lean) | Numerical $\mathcal{KL}$ solutions (Section 4.2.2) and Lyapunov comparisons (Section 5.3.2) for $\mathsf{X}_a$ and $\mathsf{X}_b$ |
| [`RunningExampleNumericalXc.lean`](Papers/arxiv_2509_24689/RunningExampleNumericalXc.lean) | Numerical Lyapunov solution and 17-step / 89-step Algorithm 1 trace for $\mathsf{X}_c$ (Section 5.3.3) |
| [`RunningExampleNumericalXd.lean`](Papers/arxiv_2509_24689/RunningExampleNumericalXd.lean) | Numerical Lyapunov solution and 234-step / 317-step Algorithm 1 trace for $\mathsf{X}_d$ (Section 5.3.3) |
| [`Remarks.lean`](Papers/arxiv_2509_24689/Remarks.lean) | Conjugacy iterates (`iterate_conj_equiv`, `iterate_conj_matrix`, Section 2.2), equilibrium-shift Lyapunov theorem (Section 5.1 Footnote 2), $\beta^*$ root & plateau analysis (Example 2), and barrier closedness vs. open-ball separation (Section 5.2 Remark 2) |
| [`Errata.lean`](Papers/arxiv_2509_24689/Errata.lean) | Self-contained counterexamples on `EuclideanSpace ℝ (Fin 2)` for the seven documented source discrepancies |

## Formalized Results Summary

| Paper Reference (`lyapunovworkarxiv.tex`) | Primary Lean Declarations |
| :--- | :--- |
| Section 2.1–2.2 (DPCP, shift, conjugacy) | `dpcpDirectValEReal_shift`, `dpcpOptVal_eq_seqSup`, `holdsMainAssum_of_isBounded_upperSemicontinuous`, `iterate_conj_equiv`, `iterate_conj_matrix` |
| Section 3.1.1–3.1.2 (Propositions 1–5, Theorem 1, Corollary 1) | `mem_bddAboveSeqSet_iff_seqLimsup_lt_top`, `coe_seqSup_eq_seqLimsup_iff`, `mem_bddAboveSeqSet_iff_gammaPairs_nonempty`, `exists_useful_optimal_affine`, `strictLimsupRanks_nonempty_iff_exists_isUsefulFun` |
| Section 3.1.3 (Propositions 6–8, Theorems 2–3, Algorithm 1, Problem 1) | `stoppingBoundFu_eq_coe_of_mem`, `floor_stoppingBoundFuReal_add_one_eq_sInf`, `stoppingBoundFu_mono_scale`, `lastMaximizerRank_le_erealFloorNat_stoppingBoundFu`, `isSeqStoppingInteger_floor_stoppingBoundFu`, `enatToEReal_lastMaximizerRank_eq_iInf`, `algoRunSteps_terminates`, `algoRunSteps_correct` (with Problem 1 solved in Theorems 4–7) |
| Section 3.2 (Proposition 9 / Khalil repair) | `Dynamics.exists_isClassK_sandwich_of_isPosDefOn`, `Dynamics.exists_isClassKOn_sandwich_of_isPosDefOn`, `Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ` |
| Section 4.1 (Lemma 1, Theorems 4–5, Remark 1) | `ODE.IsClassKL.exists_isClassKInf_exp_bound`, `kl_relaxed_construction`, `kl_classical_construction`, `kl_bound_map_zero`, `kl_bound_tendsto_zero`, `relaxed_kl_bound_not_map_zero_or_tendsto_zero` |
| Section 5.1 (Examples 1–2, Proposition 10, Corollary 2, Footnote 2) | `IsLocalLyapunov.exists_posDef_sub_decrease`, `IsLocalLyapunov.exists_posDef_comp_decrease`, `IsLocalLyapunov.equiv_norm_bounds`, `IsLocalLyapunov.of_posDef_bounded`, `isLocalLyapunov_of_translate_fixedPoint`, `posDefRatioOp_id`, `posDefRatioOp_apply_le`, `posDefRatioOp_iterate_le`, `posDefRatioOp_mem_Ioo_iff`, `runningV_isLocalLyapunov`, `runningV_posDefRatioOp_eq`, `runningAuxF_unique_root_rhoUnder` |
| Section 5.2 (Lemma 2, Remark 2, Theorems 6–7, Remarks 3–4) | `IsLocalLyapunov.bddAbove_image`, `barrierKDom_isClassKOn`, `closed_norm_lt_sup_lt`, `openBall_norm_sup_eq_endpoint`, `directLyapunov_unconditional`, `directLyapunov`, `directLyapunov_isPaperClassKL_bridge`, `continuousLyapunov_unconditional`, `continuousLyapunov`, `exists_continuousLyapunov_of_continuous`, `continuousLyapunov_strong_dom_bridge` |
| Section 4.2, Section 5.3, Appendix (Appendix Lemma) | `runningH_pos_both_coords`, `runningOmega_positivity`, `running_kl_pair_useful`, `running_lyap_pair_useful`, `running_lyap_vs_kl_comparison`, `runningInitA_kl_solution`, `runningInitB_kl_solution`, `runningInitA_lyap_comparison`, `runningInitB_lyap_comparison`, `runningInitC_lyap_solution`, `runningInitD_lyap_solution` |

## Formalization Notes

This section records mathematical discrepancies observed in the source preprint `lyapunovworkarxiv.tex` (`arXiv:2509.24689`, Assalé Adjé, *"$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak Computation Problems"*), together with machine-checked counterexamples in [`Errata.lean`](Papers/arxiv_2509_24689/Errata.lean) and exact repaired formulations in the corresponding Lean 4 modules.

---

### 1. Proposition 9 (lines 647–662) and Equation (18): Raw Radial Envelopes Are Not Strictly Increasing on Plateaus

- **Source location**: `lyapunovworkarxiv.tex`, Proposition 9, lines 647–662, citing Khalil (2002, *Nonlinear Systems*, 3rd ed., Lemma 4.3 / Appendix C.4).
- **Discrepancy**: Under the stated hypotheses ($0 \in \operatorname{int}(X)$, $f \in \operatorname{PD}(X)$ continuous, $\overline{B}(0, r) \subseteq X$ with $r > 0$, and globally $X = \mathbb{R}^d$ with $f(x) \to +\infty$ as $\|x\| \to +\infty$), Equation (18) defines the raw radial envelopes
  $$\underline{\alpha}_f(s) := \inf_{s \le \|x\| \le r} f(x), \qquad \overline{\alpha}^f(s) := \sup_{\|x\| \le s} f(x)$$
  and states that $\underline{\alpha}_f, \overline{\alpha}^f \in \mathcal{K}$ (and $\in \mathcal{K}_\infty$ globally). In general, these raw envelopes are continuous at $0$ and nondecreasing, but fail strict monotonicity whenever $f$ has a constant plateau across an annulus. (Khalil 2002, Lemma 4.3 asserts only the existence of strictly increasing continuous comparison functions $\alpha_1, \alpha_2$ sandwiching $\underline{\alpha}_f$ and $\overline{\alpha}^f$.)
- **Verified counterexample (`Errata.lean`)**:
  - `erratum_prop9_khalil_envelopes_not_classK`: takes $f(x) = \min(\|x\|, 1) + \max(\|x\| - 2, 0)$ on $\mathbb{R}^2$, $X = \mathbb{R}^2$, and $r = 3$. Every local and global assumption of Proposition 9 holds, yet both `Dynamics.posDefLowerEnvelope f 3` and `Dynamics.posDefUpperEnvelope f` equal $1$ identically on $[1, 2]$, failing strict monotonicity (`ODE.IsClassKOn _ (3 : EReal)` and `ODE.IsClassKInf`).
  - `erratum_prop9_exists_bridge`: connects directly to `Dynamics.exists_posDefEnvelope_not_strictMonoOn_fin2` in `PaperLib.Dynamics.DiscreteStability.SontagLemma`.
- **Repaired formalization (`PaperLib/Dynamics/DiscreteStability/SontagLemma.lean`)**: `Dynamics.exists_isClassK_sandwich_of_isPosDefOn`, `Dynamics.exists_isClassKOn_sandwich_of_isPosDefOn`, and `Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ` establish the existence of strictly increasing continuous comparison functions (`ODE.IsClassK`, `ODE.IsClassKOn`, `ODE.IsClassKInf`) bounding $\underline{\alpha}_f$ from below and $\overline{\alpha}^f$ from above.

---

### 2. Local-Null Ratio Operator Degeneracy (Proposition 10 Item 4, Corollary 2 Item 1, and Theorems 6–7): Ratio Operator Vanishes When a Nonzero Map Vanishes on $D$

- **Source location**: `lyapunovworkarxiv.tex`, Proposition 10 item 4 (line 947), Corollary 2 item 1 (line 966), Theorem 6 (lines 1055–1071), and Theorem 7 (lines 1084–1092).
- **Discrepancy**: Throughout the paper, $T : \mathbb{R}^d \to \mathbb{R}^d$ is only assumed globally nonzero ($T \ne 0$). When $D \in \operatorname{Sta}(T)$ (e.g., $D = \overline{B}(0, 1)$) and $T$ vanishes identically on $D$ while remaining nonzero outside $D$, a function $V \in \operatorname{PD}(D)$ satisfying $V(T(x)) \le \lambda V(x)$ for some $\lambda \in (0, 1)$ is a valid local Lyapunov function on $D$, yet
  $$N_T^D(V) = \sup_{x \in D \setminus \{0\}} \frac{V(T(x))}{V(x)} = 0 \notin (0, 1).$$
  Because $\Gamma_{\mathrm{sc}}(\nu, h)$ requires $\beta \in (0, 1)$, $(h, N_T^D(V)) \notin \Gamma(\nu)$ in this degenerate local-null regime.
- **Verified counterexample (`Errata.lean`)**:
  - `erratum_ratio_operator_zero_when_locally_null`: takes $T(x) = \max(\|x\| - 2, 0) \, x$ on $\mathbb{R}^2$ (continuous, $T(0) = 0$, $T(3, 0) = (3, 0) \ne 0$), $D = X^{\mathrm{in}} = \overline{B}(0, 1)$, $V(x) = \varphi(x) = \|x\|^2$, and $\lambda = 1/2$. All standing, local Lyapunov, DPCP, positivity, and Theorem 7 growth hypotheses are satisfied, while `posDefRatioOp T D V = 0 ∉ Set.Ioo 0 1` and `(h, (posDefRatioOp T D V).toReal) ∉ gammaPairs (dpcpStepVal X_in T φ)` for every $h$.
- **Repaired formalization (`LyapunovApproach.lean`)**: `posDefRatioOp_mem_Ioo_iff` and `IsLocalLyapunov.posDefRatioOp_toReal_mem_Ico` characterize $[0, 1)$ unconditionally and $(0, 1)$ precisely under the explicit nondegeneracy hypothesis `∃ x ∈ D, T x ≠ 0`. `directLyapunov_unconditional` and `continuousLyapunov_unconditional` prove unconditional $(h, \beta) \in \Gamma(\nu)$ existence with `posDefRatioOp.toReal ≤ β < 1`, while `directLyapunov`, `directLyapunov_isPaperClassKL_bridge` (Remark 3), and `continuousLyapunov` state the exact `posDefRatioOp` conclusion under the explicit nondegeneracy hypothesis `∃ x ∈ D, T x ≠ 0` (note that `HoldsPositivityAssum` alone does not imply `∃ x ∈ D, T x ≠ 0`, since positivity can hold at $k = 0$ as witnessed by `erratum_ratio_operator_zero_when_locally_null`).

---

### 3. Subsection 5.3.1 (lines 1111, 1118): Omitted Factor $e$ and Exponent $k$ in Running-Example Lyapunov Expressions

- **Source location**: `lyapunovworkarxiv.tex`, Subsection 5.3.1, lines 1111 and 1118.
- **Discrepancies**:
  1. Line 1111 writes $\overline{\mathsf{V}_{\mathsf{X}}}_r = \max\{r, \mathfrak{f}(r)\}$, omitting the factor $e$ on $\mathfrak{f}(r)$ arising from $\mathsf{V}(x) = \max\{\|x\|^2, e \|\mathsf{H}(x)\|^2\}$; the correct identity is $\overline{\mathsf{V}_{\mathsf{X}}}_r = \max\{r, e \mathfrak{f}(r)\}$ (as subsequently evaluated on line 1163 with $e \|\mathsf{H}(z^0)\|^2$).
  2. Line 1118 writes $\omega_{\mathsf{X}, k}^i \le \sqrt{N_{\mathsf{H}}^r(\mathsf{V}) \, \overline{\mathsf{V}_{\mathsf{X}}}_r}$ for all $k \in \mathbb{N}$, omitting the exponent $k$ on $N_{\mathsf{H}}^r(\mathsf{V})$; the actual step-$k$ bound is $\omega_{\mathsf{X}, k}^i \le \sqrt{(N_{\mathsf{H}}^r(\mathsf{V}))^k \, \overline{\mathsf{V}_{\mathsf{X}}}_r}$.
- **Verified counterexamples (`Errata.lean`)**:
  - `erratum_subsec531_stateSup_missing_e`: on $\mathsf{X}_c = \{(2.2, -2)\}$ with $r_c = 8.84$, establishes $\max\{r_c, \mathfrak{f}(r_c)\} < \overline{\mathsf{V}_{\mathsf{X}_c}} = e \mathfrak{f}(r_c)$.
  - `erratum_subsec531_missing_exponent_k`: on $\mathsf{X} = \overline{B}(0, 1)$ ($r = 1$) at step $k = 0$, establishes $\sqrt{N_{\mathsf{H}}^1(\mathsf{V}) \, \overline{\mathsf{V}_{\mathsf{X}}}} < \omega_{\mathsf{X}, 0}^1 = 1$.
- **Repaired formalization (`RunningExampleTheory.lean`)**: `running_stateSupOn_runningV`, `running_stateSupOn_runningV_le_rhoUnder`, `running_stateSupOn_runningV_gt_rhoUnder`, and `running_lyap_pair_useful` prove the exact formula $\overline{\mathsf{V}_{\mathsf{X}}} = \max\{r, e \mathfrak{f}(r)\}$ and the $(h_{\mathsf{V},r}, N_{\mathsf{H}}^r(\mathsf{V})) \in \Gamma(\omega_{\mathsf{X}}^i)$ bound with $(N_{\mathsf{H}}^r(\mathsf{V}))^k$.

---

### 4. Subsection 5.3.2 (lines 1144, 1150): Attained Point $y^2$ vs. $y^1$ for $\omega_{b,3}^2$ and Sign Typo in $y^1$

- **Source location**: `lyapunovworkarxiv.tex`, Subsection 5.3.2, lines 1144 and 1150.
- **Discrepancies**:
  1. Line 1150 writes $\pi_2(\mathsf{H}^3(y^1))$ inside the formula for $\mathfrak{F}_{\omega_b^2}(3, h_{\mathsf{V},r}, N_{\mathsf{H}}^{5.7341}(\mathsf{V}))$, whereas $\omega_{b,3}^2 = \max\{\pi_2(\mathsf{H}^3(y^1)), \pi_2(\mathsf{H}^3(y^2))\}$ is attained at $y^2$ ($\pi_2(\mathsf{H}^3(y^2)) \approx 0.04183 > 0.01393 \ge \pi_2(\mathsf{H}^3(y^1))$, matching line 875 of Section 4.2.2 and the reported numerical stopping bound $\approx 8.04905$).
  2. Line 1144 prints $y^1 = (-2.3, -0.013)^\intercal$ instead of $y^1 = (-2.3, 0.013)^\intercal$ defined on line 794 of Section 4.2.2.
- **Verified counterexamples (`Errata.lean`)**:
  - `erratum_subsec532_wrong_maximizer_point`: proves $\pi_2(\mathsf{H}^3(y^1)) \le 0.01393 < 0.041 \le \pi_2(\mathsf{H}^3(y^2))$ and $\omega_{b,3}^2 = \pi_2(\mathsf{H}^3(y^2)) \ne \pi_2(\mathsf{H}^3(y^1))$.
  - `erratum_subsec532_sign_typo_y1`: verifies $(-2.3, -0.013)^\intercal \notin \mathsf{X}_b$ and separates its third iterate from $\pi_2(\mathsf{H}^3(y^1))$ and $\omega_{b,3}^2$.
- **Repaired formalization (`RunningExampleNumericalKL.lean`)**: `runningInitB_iterates`, `runningInitB_kl_solution`, and `runningInitB_lyap_comparison` formalize the exact bounds using $\omega_{b,3}^2 = \pi_2(\mathsf{H}^3(y^2))$.

---

### 5. Section 5.1 (line 928): Continuity and $0 \in \operatorname{int}(\mathcal{D})$ Do Not Imply Definition 6(1) on Unbounded Domains

- **Source location**: `lyapunovworkarxiv.tex`, Section 5.1, line 928.
- **Discrepancy**: Line 928 states unconditionally that if $V$ is continuous and $\mathcal{D}$ contains $0$ in its interior, then by Proposition 9 condition (1) of Definition 6 ($\alpha_1(\|x\|) \le V(x) \le \alpha_2(\|x\|)$ on $\mathcal{D}$) is equivalent to $V \in \operatorname{PD}(\mathcal{D})$. While the reverse implication holds on closed balls (Proposition 9) and more generally on bounded domains $\mathcal{D}$, it fails when $\mathcal{D}$ is unbounded (where $V(x)$ can decay to $0$ along an unbounded sequence even with $V \in \operatorname{PD}(\mathcal{D})$ continuous and geometrically decreasing under $F$).
- **Verified counterexample (`Errata.lean`)**:
  - `erratum_unbounded_posDef_not_localLyapunov`: takes $\mathcal{D} = \mathbb{R}^2$, $F(x_1, x_2) = (0, x_2 / 2)$, and $V(x_1, x_2) = x_1^2 / (1 + x_1^4) + x_2^2$. Then $\mathcal{D} \in \operatorname{Sta}(F)$, $0 \in \operatorname{int}(\mathcal{D})$, $V$ is continuous and positive definite on $\mathcal{D}$, and $V(F(x)) \le \frac{1}{4} V(x)$ on $\mathcal{D}$, yet no $\alpha_1 \in \mathcal{K}_{a_1}$ can satisfy both $\|x\| < a_1$ (forcing $a_1 = +\infty$) and $\alpha_1(\|x\|) \le V(x)$ for all $x \in \mathcal{D}$, so $V$ is not a local Lyapunov function on $\mathcal{D}$.
- **Repaired formalization (`LyapunovApproach.lean`)**: `IsLocalLyapunov.of_posDef_closedBall` proves sufficiency on closed balls $\overline{B}(0, r) \in \operatorname{Sta}(F)$, and `IsLocalLyapunov.of_posDef_bounded` proves sufficiency on general bounded sets $X \in \operatorname{Sta}(F)$ with $0 \in \operatorname{int}(X)$.

---

### 6. Section 5.1 (lines 923–926): Fixed-$V$ Decrease Equivalence Converses Fail

- **Source location**: `lyapunovworkarxiv.tex`, Section 5.1, lines 923–926.
- **Discrepancy**: Lines 923–926 assert that for a local Lyapunov function candidate $V$, the geometric decrease condition $\exists \lambda \in (0, 1),\, V \circ F \le \lambda V$ can be *equivalently replaced* by (1) $V \circ F \le V - \alpha \circ \|\cdot\|$ for continuous positive-definite $\alpha : \mathbb{R}_+ \to \mathbb{R}_+$, or (2) $V \circ F \le \rho \circ V$ for continuous positive-definite $\rho : \mathbb{R}_+ \to \mathbb{R}_+$ with $\mathrm{Id} - \rho$ positive definite. While the forward implications hold (`→`), the fixed-$V$ reverse implications (`←`) fail even on a compact ball $X = \overline{B}(0, 1)$ with $0 \in \operatorname{int}(X)$, continuous $F$ and $V$, and $V$ satisfying Definition 6(1).
- **Verified counterexample (`Errata.lean`)**:
  - `erratum_fixedV_decrease_converses_false`: takes $X = \overline{B}(0, 1) \subset \mathbb{R}^2$, $F(x) = (1 / \sqrt{1 + \|x\|^2})\, x$, $V(x) = \|x\|^2$, $\alpha(s) = s^4 / (1 + s^2)$, and $\rho(s) = s / (1 + s)$. All standing assumptions, Definition 6(1), and both decrease conditions (1) and (2) hold on $X$, yet $\lim_{x \to 0,\, x \ne 0} V(F(x))/V(x) = 1$, so no $\lambda \in (0, 1)$ satisfies $V(F(x)) \le \lambda V(x)$ on $X$ and `¬ IsLocalLyapunov F X V`.
- **Repaired formalization (`LyapunovApproach.lean`)**: `IsLocalLyapunov.exists_posDef_sub_decrease` and `IsLocalLyapunov.exists_posDef_comp_decrease` formalize the valid forward implications from Definition 6(2) to conditions (1) and (2).

---

### 7. Subsection 5.3.2 (line 1124): Missing Square in $\overline{\|\cdot\|_{\mathsf{X}}} = \overline{\mathsf{V}_{\mathsf{X}}}_r$

- **Source location**: `lyapunovworkarxiv.tex`, Subsection 5.3.2, line 1124.
- **Discrepancy**: Line 1124 deduces from $\mathsf{V}(x) = \|x\|^2$ on $\mathsf{X} \subseteq \overline{B}(0, \sqrt{r})$ ($r < \underline{\rho}$) that $\overline{\|\cdot\|_{\mathsf{X}}} = \overline{\mathsf{V}_{\mathsf{X}}}_r$, omitting the square on the left-hand side; the actual identity is $\overline{\mathsf{V}_{\mathsf{X}}}_r = (\overline{\|\cdot\|_{\mathsf{X}}})^2$ (which also matches the paper's subsequent evaluation $h_{\mathsf{V}, r}(s) = \sqrt{s\,\overline{\mathsf{V}_{\mathsf{X}}}_r} = \overline{\|\cdot\|_{\mathsf{X}}}\sqrt{s} = h_r(s)$ on lines 1125–1127).
- **Verified counterexample (`Errata.lean`)**:
  - `erratum_subsec532_norm_sup_ne_lyap_sup`: on $\mathsf{X}_a$ (`runningInitA`), proves $\mathsf{V}(x) = \|x\|^2$ for all $x \in \mathsf{X}_a$, $\overline{\mathsf{V}_{\mathsf{X}_a}} = 1.85$, $\overline{\|\cdot\|_{\mathsf{X}_a}} = \sqrt{1.85}$, and hence $\overline{\|\cdot\|_{\mathsf{X}_a}} \ne \overline{\mathsf{V}_{\mathsf{X}_a}}$.
- **Repaired formalization (`RunningExampleTheory.lean`)**: `running_lyap_vs_kl_comparison` proves `stateSupOn runningV X = (stateSupOn (fun x ↦ ‖x‖) X) ^ 2` and deduces `runningHLyapFun X s = runningHKLFun X s` for all $s \ge 0$.

---

*Minor benign notation typos*: `lyapunovworkarxiv.tex` line 263 prints $\varphi : \mathbb{R}^d \to \mathbb{R}^d$ (vs. $\mathbb{R}^d \to \mathbb{R}$ on line 671), and line 1163 prints $\max\{\|z^1\|^2, \|z^2\|\}$ (missing the square on $\|z^2\|^2 = 8.5$ while still evaluating $r^d = \|z^1\|^2 = 8.9$). Neither affects any theorem or numerical value.
