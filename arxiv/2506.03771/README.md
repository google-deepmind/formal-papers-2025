# Toward Entailment Checking: Explore Eigenmarking Search (`arXiv:2506.03771`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tatpong Katanyukul, *"Toward Entailment Checking: Explore Eigenmarking Search"* (`arXiv:2506.03771`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Toward Entailment Checking: Explore Eigenmarking Search*
- **Author(s)**: Tatpong Katanyukul
- **Copyright**: Copyright © 2025 Tatpong Katanyukul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03771 (`arXiv:2506.03771v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

The paper studies quantum search mechanisms ("eigenmarking") built on Grover's algorithm for propositional entailment checking, where the central task is to distinguish the no-winner scenario (no entailment violation, $\alpha \models \beta$) from all scenarios with at least one winner ($\alpha \not\models \beta$).

This formalization establishes, under standard Lean axioms:

1. **Background (`Background.lean`, Section 2, `main.tex:150-242`)**: semantic propositional entailment on `Cslib.Logic.PL.Proposition`, its equivalence with unsatisfiability of $\alpha \wedge \neg \beta$ and with no-winner search (`entails_iff_not_satisfiable_and_not`, `entails_iff_no_winner`), unitarity and involutivity of $X$ and $H$ via `Cslib.Quantum.pauliX` and `Cslib.Quantum.Gate.hadamardMatrix`, and the single-qubit Born-rule measurement example via `Cslib.Quantum.measureProb` and `Cslib.Quantum.measure`.
2. **Grover Algorithm and Appendix (`Grover.lean`, Section 3 & Appendix, `main.tex:243-474, 962-1050`)**: step-by-step single-winner state evolution (Eqs. (1)–(7)), coupled amplitude recurrences $k_j, \ell_j$, the Appendix trigonometric proof of the closed form $k_j = \sin((2j + 1)\theta)$ and $\ell_j = \cos((2j + 1)\theta) / \sqrt{N - 1}$ for all $N \ge 2$ (`groverAmpPair_closed_form`), direct bridges to `Cslib.Quantum.run_grover` and `Cslib.Quantum.grover_success`, and the worked two-qubit ($n = 2$, $\mathbf{x}' = 01$) example achieving probability $1$ in $J = 1$ step (`grover_two_qubit_example_prob_one`).
3. **Three Quantum Eigenmarking Schemes (`Eigenmarking.lean`, `NullMarking.lean`, `SubtleMarking.lean`, Sections 4–5 & Appendix, `main.tex:477-736, 865-960`)**: exact general-$n$ unitary state evolutions on `EuclideanSpace ℂ`, exact closed-form Born-rule marginal probabilities (`Cslib.Quantum.measureProb`), marking factors $M = (w - w_0)/(w + w_0)$, global and local relative winning margins $W = (c - c')/c'$, and exact entailment-checking characterizations for every $n$:
   - **Eigenmarking**: $M = 0 \iff \alpha \models \beta$, $M > 0 \iff \alpha \not\models \beta$, and every winning state under prefix `01` strictly dominates every other state in the register (`eigenmark_winner_strictly_dominates`, `eigenmarkGlobalMargin_pos`).
   - **Null marking**: prefix `11` identically mirrors prefix `01` (`nullmarkProb_prefix11_eq_prefix01`), $|1,0,1\ldots 1\rangle$ strictly dominates in the no-winner case with $M = -(4N^2 - N)/(10N^2 - 5N + 1) < 0$ ($-20/47$ at $n = 2$), $|1,0,1\ldots 1\rangle$ is suppressed when $1\ldots 1$ is a winner (`nullmark_null_suppressed_of_allOnes_win`), $M < 0 \iff \alpha \models \beta$, $W_{\mathrm{local}} > 0$, and $W_{\mathrm{global}} = 0$.
   - **Subtle marking**: every post-diffusion amplitude is real and takes only two values (`subtlemarkState_apply`, `subtlemarkProb_eq`), $M = -(2N^2 - N)/(3N^2 - 3N + 1) < 0$ in the no-winner case ($-28/37$ at $n = 2$), $M < 0 \iff \alpha \models \beta$, $W_{\mathrm{local}} > 0$ for all $n \ge 1$, and $W_{\mathrm{global}} > 0$ iff $W = \{1\ldots 1\}$.
4. **Comparative Distinguishability (`Comparison.lean`, Sections 5–6, `main.tex:737-832`)**: exact worst-case distinguishability formulas for all three schemes and their universal ordering $0 < D_{\mathrm{eigen}}(n) < D_{\mathrm{null}}(n) < D_{\mathrm{subtle}}(n)$ for every $n \ge 1$ (`worstDist_ordering`), uniqueness of Eigenmarking's universal positive global winning margin (`eigenmark_unique_universal_global_margin`), verification of Table 3's average-case distinguishability formula, and a joint non-degenerate two-qubit end-to-end entailment witness (`entailment_end_to_end_witness`).

**Scope note on empirical simulations**: The paper's finite-shot Qiskit Aer Monte Carlo experiments (40 repetitions of 1024 shots on $n = 2$, Tables 1–3 and Appendix histograms) are empirical simulator outputs rather than theorems; this formalization proves the exact analytical Born-probability counterparts for every $n \ge 1$ together with exact algebraic verification of the paper's metric definitions and formulas.

## Module Structure

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2506_03771.Defs` | §§2–5 (`main.tex:152-763`) | `evalProp`, `Entails`, `entailmentViolation`, `phaseRotMatrix`, `avgMatrix`, `inversionAboutMean`, `phaseOracleOp`, `ctrlPhaseRot`, `multiCtrlPhaseRot`, `markingFactor`, `winningMargin`, `worstCaseDistinguishability`, `averageCaseDistinguishability` |
| `Papers.arxiv_2506_03771.Background` | §2 (`main.tex:150-242`) | `entails_iff_not_satisfiable_and_not`, `entails_iff_no_winner`, `notMatrix_mem_unitaryGroup`, `hadamardMatrix_mem_unitaryGroup`, `measureProb_plusState` |
| `Papers.arxiv_2506_03771.Grover` | §3 & Appendix (`main.tex:243-474, 962-1050`) | `hadamard_ground_eq_groverState`, `oracle_apply_groverState`, `inversionAboutMean_groverState`, `groverStep_iterate_uniform`, `groverAmpPair_closed_form`, `grover_run_matches_recurrence`, `grover_success_recall`, `grover_two_qubit_example_prob_one`, `appendix_k1_intermediate_counterexample`, `appendix_k1_intermediate_repaired` |
| `Papers.arxiv_2506_03771.Eigenmarking` | §§4–5 (`main.tex:486-528, 603-634, 808-809, 866-899`) | `eigenmarkState`, `eigenmarkProb_eq`, `eigenmark_no_winner_prefix_standout`, `eigenmark_winner_strictly_dominates`, `eigenmarkFactor_eq_zero_iff_no_winner`, `eigenmarkFactor_entailment_iff`, `eigenmarkGlobalMargin_pos`, `eigenmarkLocalMargin_pos` |
| `Papers.arxiv_2506_03771.NullMarking` | §§4–5 & Appendix (`main.tex:530-540, 636-640, 901-931`) | `nullmarkState`, `nullmarkProb_prefix11_eq_prefix01`, `nullmark_no_winner_null_dominates`, `nullmark_null_suppressed_of_allOnes_win`, `nullmarkFactor_no_winner`, `nullmarkFactor_entailment_iff`, `nullmarkGlobalMargin_eq_zero`, `nullmarkLocalMargin_pos` |
| `Papers.arxiv_2506_03771.SubtleMarking` | §§4–5 & Appendix (`main.tex:542-575, 642-648, 813-820, 933-960`) | `subtlemarkState`, `subtlemarkState_apply`, `subtlemarkProb_eq`, `subtlemark_no_winner_null_dominates`, `subtlemarkFactor_no_winner`, `subtlemarkFactor_entailment_iff`, `subtlemarkLocalMargin_pos`, `subtlemarkGlobalMargin_eq_zero_of_exists_other_winner`, `subtlemarkGlobalMargin_pos_of_only_allOnes` |
| `Papers.arxiv_2506_03771.Comparison` | §§5–6 (`main.tex:737-832`) | `eigenmarkWorstDist_eq`, `nullmarkWorstDist_eq`, `subtlemarkWorstDist_eq`, `worstDist_ordering`, `eigenmark_unique_universal_global_margin`, `table3_eigen_avg_dist_k4`, `table3_eigen_avg_dist_k3_counterexample`, `entailment_end_to_end_witness` |

## Upstream Declarations Reused

- `Cslib.Logic.PL.Proposition` (`Cslib.Logics.Propositional.Defs`)
- `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.measure` (`CslibFrontier.Foundations.Quantum.Measurement`)
- `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ` (`CslibFrontier.Foundations.Quantum.Pauli`)
- `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.unitaryEquiv` (`CslibFrontier.Computability.Circuit.Quantum.Basic`)
- `Cslib.Quantum.hadamardTransform` (`CslibFrontier.Foundations.Quantum.HadamardTransform`)
- `Cslib.Quantum.grover`, `Cslib.Quantum.groverAngle`, `Cslib.Quantum.run_grover`, `Cslib.Quantum.grover_success` (`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`)
- `Matrix.groverMatrix` (`PaperLib.LinearAlgebra.Matrix.Permutative.Grover`)

## Formalization Notes

1. **Appendix intermediate expression for $k_1$ (`main.tex:979`, `arXiv:2506.03771`)**:
   In the Appendix derivation of the base case $j = 1$, the intermediate displayed line at `main.tex:979` writes
   $$k_1 = \frac{N - 2}{N}\sin(\theta) + \frac{2(N - 1)}{N}\cos(\theta)$$
   in place of $\frac{N - 2}{N}\sin(\theta) + \frac{2\sqrt{N - 1}}{N}\cos(\theta)$. Since $\ell_0 = \frac{1}{\sqrt{N}} = \frac{\cos\theta}{\sqrt{N - 1}}$, the literal expression at `main.tex:979` carries an extra factor of $\sqrt{N - 1}$ in the second term and fails for $N \ge 3$ (e.g., at $N = 4$, $k_1 = 1$ while the literal right-hand side equals $(1 + 3\sqrt{3})/4 \ne 1$, proved in `Papers.arxiv_2506_03771.appendix_k1_intermediate_counterexample`). The next line (`main.tex:990`, $k_1 = \cos(2\theta)\sin(\theta) + \sin(2\theta)\cos(\theta)$) and the final closed forms (`main.tex:458, 461, 1005, 1007, 1033, 1045`) are valid; the corrected intermediate identity is proved in `Papers.arxiv_2506_03771.appendix_k1_intermediate_repaired`.

2. **Index count $K$ in average-case distinguishability (`main.tex:758-762`, `arXiv:2506.03771`)**:
   In Section 5, `main.tex:758` defines $d = \sqrt[K]{\prod_{i > 0} (\bar{M}_i - \bar{M}_0)}$, and `main.tex:762` writes $K = N - 1$. In the two-qubit experiments ($N = 2^2 = 4$ states, `main.tex:251`), there are $5$ winner-count scenarios $i \in \{0, 1, 2, 3, 4\}$ and thus $K = 4$ positive-winner factors ($i \in \{1, 2, 3, 4\}$, i.e., one fewer than the $N + 1$ total scenarios rather than $N - 1 = 3$). Using $K = 4$ on Table 1's reported Eigenmarking means `(0.01, 0.44, 0.46, 0.45, 0.95)` matches Table 3's `0.532` and `53.188` (`Papers.arxiv_2506_03771.table3_eigen_avg_dist_k4`), whereas taking $K = 3$ yields a value strictly below `0.44` (`Papers.arxiv_2506_03771.table3_eigen_avg_dist_k3_counterexample`).

3. **Phase-rotation matrix convention (`main.tex:263, 495, 506, 555`)**:
   All three schemes are formalized using the exact phase-rotation matrix $R_z(\theta) = \mathrm{diag}(1, e^{i\theta})$ defined at `main.tex:263` and used in the algebraic specifications of $U_f$, $\mathbf{CR}(\theta)$, and $\mathrm{MCR}(\theta)$. Under this exact operator definition, all structural and comparative properties reported in Sections 4–6 (no-winner vs. positive-winner separation for every scheme, prefix-`11`/`01` mirroring in Null marking, two-valued real amplitudes in Subtle marking, universal positive global winning margin exclusively for Eigenmarking, and the ordering $0 < D_{\mathrm{eigen}} < D_{\mathrm{null}} < D_{\mathrm{subtle}}$) hold analytically for every $n \ge 1$.
