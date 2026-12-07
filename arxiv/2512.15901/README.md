# Closed-Form Optimal Quantum Circuits for Single-Query Identification of Boolean Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leonardo Bohac, *Closed-Form Optimal Quantum Circuits for Single-Query Identification of Boolean Functions* (`arXiv:2512.15901`).

## Source & Attribution

- **Title**: *Closed-Form Optimal Quantum Circuits for Single-Query Identification of Boolean Functions*
- **Author(s)**: Leonardo Bohac
- **Copyright**: Copyright © 2025 Leonardo Bohac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15901 (`arXiv:2512.15901v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes, without `sorry` or external axioms, all mathematical claims of `arXiv:2512.15901`:

1. **Symmetry and universal optimality ($P_\star = 3/4$):** The four one-bit Boolean oracle unitaries form an abelian Klein-four subgroup $G = \{I,\, I \otimes X,\, \mathrm{CNOT}_{01},\, (I \otimes X)\mathrm{CNOT}_{01}\} \le U(4)$ satisfying $O_{f_0} + O_{f_1} = O_{f_2} + O_{f_3}$. For any finite-group equiprobable geometrically uniform pure-state ensemble, the square-root measurement (SRM) is globally POVM-optimal and achieves $(\mathrm{Tr}\sqrt{\Gamma})^2 / |G|^2$. Combining this with the rank-3 nullspace constraint from $O_{f_0} + O_{f_1} = O_{f_2} + O_{f_3}$ yields $P_{\mathrm{succ}} \le 3/4$ for every two-qubit unitary protocol and every general POVM, even with an arbitrary finite ancilla register.
2. **Separable optimal probe state:** The unit vector $|\phi\rangle = a|00\rangle + b|01\rangle + a|10\rangle + b|11\rangle$ with $a = (1+\sqrt{2})/(2\sqrt{3})$ and $b = (1-\sqrt{2})/(2\sqrt{3})$ factors as $|+\rangle \otimes (\sqrt{2}a|0\rangle + \sqrt{2}b|1\rangle)$, is prepared from $|00\rangle$ by $U_0 = H \otimes R_y(\theta_0)$ with zero entangling gates, and induces the optimal Gram matrix $G^\star$ with eigenvalues $(4/3, 4/3, 4/3, 0)$.
3. **Closed-form measurement unitary and two-CNOT circuit:** The real symmetric unitary $U_1$ with entries $\gamma = 1/(2\sqrt{2})$, $\alpha = 1/2 + \gamma$, $\beta = 1/2 - \gamma$ realizes the exact square-root measurement on all four post-oracle states via computational-basis readout, identifies every $f_m$ with exact probability $3/4$, and decomposes identically as $(I \otimes H)(R_y(\theta_3) \otimes R_y(\theta_4))\,\mathrm{CNOT}_{01}\,(R_y(\theta_1) \otimes R_y(\theta_2))\,\mathrm{CNOT}_{10}\,(I \otimes H)$ with $\theta_1 = -3\pi/4$, $\theta_2 = -\pi/2$, $\theta_3 = \pi/4$, $\theta_4 = \pi/2$, using $2$ CNOTs and $8$ single-qubit gates outside the oracle ($2$ in preparation, $6$ in measurement).

## Module Structure

- `Papers/arxiv_2512_15901/Defs.lean`: computational-basis ordering, four one-bit Boolean functions, coherent quantum oracle `O_f`, order-4 symmetry subgroup `G`, linear relation `O_{f₀} + O_{f₁} = O_{f₂} + O_{f₃}`, and unitary/POVM success probabilities.
- `Papers/arxiv_2512_15901/Optimality.lean`: frame operator and square-root measurement (`squareRootPOVM`), general finite-group geometrically uniform SRM optimality theorem, spectrum and square-root trace of `G⋆`, and universal `3 / 4` upper bounds over unitary protocols and ancilla-assisted POVMs.
- `Papers/arxiv_2512_15901/Circuit.lean`: `R_y(θ)` gates, Kronecker gate composition, separable optimal probe `|φ⟩`, `U₀ = H ⊗ R_y(θ₀)`, closed-form `U₁`, exact SRM equivalence, exact 6-layer two-CNOT decomposition, end-to-end circuit `fullCircuit`, fixed gate set, and gate-count accounting.
- `Papers/arxiv_2512_15901/Main.lean`: headline optimality, zero-ancilla attainment, complete constructive circuit theorem, and probe-choice sharpness / non-vacuity witnesses.
- `Papers/arxiv_2512_15901.lean`: top-level public re-export module.

## Paper-to-Lean Fidelity Mapping

All declarations live under `namespace Papers.arxiv_2512_15901`.

| Paper reference (`main.tex`) | Lean declaration |
|---|---|
| Four one-bit Boolean functions $f_0, f_1, f_2, f_3$ (§2, lines 87–93) | `boolFun`, `boolFunEquiv` |
| Quantum oracle $O_f \lvert x\rangle\lvert y\rangle = \lvert x\rangle\lvert y \oplus f(x)\rangle$ (`eq:oracle`, lines 95–98) | `oraclePlacedGate`, `oracleUnitary`, `oracleEval`, `oracleEval_ket` |
| Basis ordering $\lvert 0\rangle=\lvert 00\rangle,\dots,\lvert 3\rangle=\lvert 11\rangle$ (§2, lines 109–121) | `basisEquiv` |
| Average success probability $P_{\mathrm{succ}}(U_0, U_1)$ (`eq:psucc`, lines 125–131) | `unitarySuccessProb`, `twoQubitPovmSuccessProb`, `povmSuccessProb`, `unitarySuccessProb_eq_povmSuccessProb` |
| Symmetry group $G = \{I, I \otimes X, \mathrm{CNOT}_{01}, (I \otimes X)\mathrm{CNOT}_{01}\}$ (§3.1, lines 137–142) | `oracleGroupHom`, `oracleSubgroup`, `natCard_oracleSubgroup`, `oracleUnitary_{zero,one,two,three}_eq`, `postOracleState_eq_groupAction` |
| SRM optimality for geometrically uniform pure-state ensembles (§3.1, lines 143–147) | `squareRootPOVM`, `squareRootPOVM_avg_success_guEnsemble`, `povm_avg_success_le_squareRootPOVM` |
| Optimal Gram matrix $G^\star$, eigenvalues $(4/3, 4/3, 4/3, 0)$, $P_\star = 3/4$ (`eq:gram_opt`, lines 151–169) | `optimalGram`, `optimalGram_charpoly`, `optimalGram_eigenvalues_multiset`, `optimalGram_eigenvalues₀_list`, `optimalGram_trace_sqrt`, `optimalGram_srm_value` |
| Universal $3/4$ upper bound (unitaries, 2-qubit POVMs, ancilla POVMs) (§3.2, §5.2) | `unitarySuccessProb_le_three_fourths`, `twoQubitPovmSuccessProb_le_three_fourths`, `povmSuccessProb_le_three_fourths` |
| Separable optimal probe $\lvert\phi\rangle$ and product factorization (`eq:phi_opt`, lines 176–192) | `probeA`, `probeB`, `optimalProbe`, `optimalProbe_eq_linear_comb`, `norm_optimalProbe`, `optimalProbe_eq_prodState` |
| Preparation unitary $U_0 = H \otimes R_y(\theta_0)$ and $U_0\lvert 00\rangle = \lvert\phi\rangle$ (`eq:U0`, lines 194–200) | `theta0`, `prepUnitary`, `prepUnitary_apply_zero`, `gram_postOracleState_optimalProbe` |
| Closed-form measurement unitary $U_1$ and $P_{\mathrm{succ}} = 3/4$ (`eq:U1_matrix`, lines 204–227) | `measGamma`, `measAlpha`, `measBeta`, `measUnitary`, `measUnitary_oracle_prob`, `unitarySuccessProb_optimal`, `measurementPOVM_measUnitary_eq_squareRootPOVM` |
| Two-CNOT decomposition of $U_1$ (`eq:U1_decomp`, lines 228–245) | `theta1`, `theta2`, `theta3`, `theta4`, `measUnitary_decomp` |
| End-to-end circuit, fixed gate set, and gate-count table (§4.3, lines 247–269) | `prepCircuit`, `measCircuit`, `fullCircuit`, `fullCircuit_measureProb`, `fullCircuit_measure`, `fullCircuit_avg_success`, `fixedGateSet`, `prepCircuit_isOver`, `measCircuit_isOver`, `twoQubitCount_prepCircuit`, `twoQubitCount_measCircuit`, `twoQubitCount_nonOracle`, `prepCircuit_length`, `measCircuit_length`, `measCircuit_singleQubit_count` |
| Combined headline theorems & sharpness witnesses (§1, §3–§4, §6) | `optimal_single_query_identification_unitary`, `optimal_single_query_identification_povm`, `optimal_single_query_identification_ancilla_povm`, `explicit_optimal_circuit_theorem`, `twoQubitPovmSuccessProb_ket_zeroBits_le_half`, `nonvacuity_optimal_protocol` |

## Upstream Carriers Reused

- **CslibFrontier (`Cslib.Quantum`, `Cslib.Circuits.Frontier`):** `Qubits`, `Gate`, `PlacedGate`, `Circuit`, `unitaryEquiv`, `place`, `Gate.hadamard`, `Gate.cnot`, `Gate.not`, `xorQuery`, `POVM`, `ket`, `measureProb`, `prodState`, `pureState`, `twoQubitCount`, and positive-semidefinite matrix trace lemmas.
- **Mathlib:** `Matrix.gram`, `Matrix.PosSemidef`, `Matrix.IsHermitian.eigenvalues`, `CFC.sqrt`, `Matrix.kronecker`, `EuclideanSpace`, and trigonometric identities.
