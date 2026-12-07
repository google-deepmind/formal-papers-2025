# Non-Clifford Gates are Required for Long-Term Memory (`arXiv:2510.08451`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jon Nelson, Joel Rajakumar, and Michael J. Gullans,
*Non-Clifford Gates are Required for Long-Term Memory* (`arXiv:2510.08451`).

## Source & Attribution

- **Title**: *Non-Clifford Gates are Required for Long-Term Memory*
- **Author(s)**: Jon Nelson, Joel Rajakumar, Michael J. Gullans
- **Copyright**: Copyright © 2025 Jon Nelson, Joel Rajakumar, Michael J. Gullans (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08451 (`arXiv:2510.08451v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every compiled definition, lemma, fact, theorem, and operational consequence in `arXiv:2510.08451`
is formalized `sorry`-free and unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2510_08451`, exported through `Papers/arxiv_2510_08451.lean`.

The formalization proves that any $d$-layer circuit on $n \ge 2$ qubits composed of arbitrary
(not necessarily local) Clifford gates and arbitrary single-qubit reset gates (including resets to
arbitrary mixed or magic states), followed after each layer by independent single-qubit depolarizing
noise of strength $\gamma \in (0, 1]$ on every qubit, loses memory of its input in trace norm:
whenever $d \ge 216\,\gamma^{-1} \log(n) \log(n / \epsilon)$,
$$\|\Phi(\rho) - \Phi(\sigma)\|_1 \le \epsilon$$
for all pairs of $n$-qubit density matrices $\rho, \sigma$ and all $\epsilon > 0$.

### Upstream Primitives Reused

- `CslibFrontier.Foundations.Quantum.Pauli` (`Cslib.Quantum.pauliX`, `pauliZ`)
- `CslibFrontier.Foundations.Quantum.PauliTwirl` (`Cslib.Quantum.pauliString`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceLeft`, `partialTraceRight`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry` (`Cslib.Quantum.densityConj`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance` (`Cslib.Quantum.traceDistance`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing` (`Matrix.traceNorm`, `traceNorm_add_le`, `traceNorm_smul`, `traceNorm_isometry_conj`, `traceNorm_kraus_le`, `traceDistance_le_one`, `traceDistance_sum_smul_le`, `Cslib.Quantum.helstrom_success_le`)
- `CslibFrontier.Foundations.Quantum.POVM.Mixture` (`Cslib.Quantum.isDensityMatrix_pmf_sum`)
- `CslibFrontier.Probability.PMF.{Coin, Event}` & `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.coin`, `pi`, `toOuterMeasure_apply_toReal`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_08451/PauliClifford.lean` | Phaseless Paulis $\hat{\mathsf{P}}_n$, Pauli group $\mathsf{P}_n$, Clifford group $\mathsf{C}_n$, Pauli expansion, and low-weight counting bounds |
| `Papers/arxiv_2510_08451/Channels.lean` | Hilbert–Schmidt adjoints, Pauli transfer matrix, reset channels, depolarizing noise layers, and stochastic decompositions |
| `Papers/arxiv_2510_08451/TwoQubitContraction.lean` | Exact 2-qubit depolarizing layer contraction `‖D_γ(Δ)‖₁ ≤ (1 - γ) ‖Δ‖₁` on Hermitian traceless `Δ` |
| `Papers/arxiv_2510_08451/Circuit.lean` | Noisy Clifford-reset circuits, deterministic channels $\Phi_b$ and adjoints $\Phi_b^\dagger$, symbolic Pauli trajectories, and Definition 3.2 |
| `Papers/arxiv_2510_08451/SurvivalProbability.lean` | Lemma 3.1 (reduction to Pauli survival probability), exact single-Pauli survival probability, and Fact 3.3 |
| `Papers/arxiv_2510_08451/BatchedCounting.lean` | Lemma 3.4 (batched counting argument) in explicit and $O(\cdot)$ forms, plus $n = 0, 1$ companions |
| `Papers/arxiv_2510_08451/MainTheorem.lean` | Theorem 1.1 in explicit and $O(\cdot)$ forms, $n = 0, 1$ companions, Holevo–Helstrom distinguishability bound, and concrete 2-qubit CNOT + reset non-vacuity witness |
| `Papers/arxiv_2510_08451.lean` | Umbrella re-exporting all modules |

## Formalized Results

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2510_08451` |
| :--- | :--- |
| Section 2.1: Pauli & Clifford groups $\hat{\mathsf{P}}_n, \mathsf{P}_n, \mathsf{C}_n$ (`main.tex:319-336`) | `PhaselessPauli`, `PauliGroupElement`, `pauliGroupSet`, `IsClifford`, `pauli_expansion`, `IsClifford.conjTranspose` |
| Section 2.2: Depolarizing noise, reset channels, adjoints & PTM (`main.tex:337-391`) | `IsChannelAdjoint`, `pauliTransferMatrix`, `depolLayer`, `depolLayer_eq_sum_depolErrorMask`, `resetChannel`, `resetAdjoint`, `resetAdjoint1_bloch`, `resetAdjoint_pauliMatrix` |
| **Theorem 1.1** (`theorem:main`, `main.tex:279-284`) | `main_theorem_explicit` ($C = 216$), `main_theorem` ($O(\cdot)$ form), `main_theorem_one_qubit`, `main_theorem_zero_qubits` |
| Operational distinguishability remark (`main.tex:285`) | `distinguisher_success_prob_le` |
| **Lemma 3.1** (`lemma:survival_probability`, `main.tex:400-423`) | `survival_probability_reduction`, `exists_nonIdentity_of_sampledChannel_ne` |
| **Definition 3.2** (`main.tex:428-434`) | `NoisyCliffordResetCircuit.weightSet`, `weightGeSet`, `weightLtSet` |
| **Fact 3.3** (`main.tex:436-438`) | `survival_prob_le_of_mem_weightSet`, `survival_prob_le_of_mem_weightGeSet`, `prob_sampledAdjoint_ne_zero` |
| **Lemma 3.4** (`lemma:counting`, `main.tex:444-484`) | `batched_counting_bound_explicit` ($C = 72$), `batched_counting_bound` ($O(\cdot)$ form), `batched_counting_bound_one_qubit`, `batched_counting_bound_zero_qubits` |
| Joint non-vacuity witness | `cnot2Matrix`, `isClifford_cnot2Matrix`, `nonvacuity_main_theorem` |

## Implementation Notes

- **Uniformity in $\gamma \in (0, 1]$ and $\epsilon > 0$:** The paper's proof of Lemma 3.4 bounds $|G_j| \le d' (9n)^{w_j}$ via minimum weight in each batch of $d'$ layers (treating $\gamma$ as constant). In `BatchedCounting.lean`, filtering by total/average batch weight (`totalAdjointWeight s < w * d'`) and double-counting over intermediate steps of weight `< 2 w` yields the deterministic bound `card_batchImageG_le`: $|G_j| \le (9n^2)^{w_j}$ with no $d'$ factor. Consequently, Lemma 3.4 (`C = 72`) and Theorem 1.1 (`C = 216`, combining with `traceNorm_circuitChannel_two_le` for $n = 2, 1 < \epsilon < 2$) hold uniformly for all $n \ge 2$, $\gamma \in (0, 1]$, and $\epsilon > 0$ without any $\log(1/\gamma)$ factor or $\epsilon \le 1$ restriction.
- **Small-$n$ edge cases ($n = 0, 1$):** Since $\log(1) = 0$, the asymptotic formula $C \gamma^{-1} \log(n) \log(n / \epsilon)$ vanishes at $n = 1$; accordingly `main_theorem` and `batched_counting_bound` assume $n \ge 2$, and dedicated companion theorems cover $n = 1$ (`main_theorem_one_qubit`, `batched_counting_bound_one_qubit`) and $n = 0$ (`main_theorem_zero_qubits`, `batched_counting_bound_zero_qubits`).
- **Projective Pauli survival predicate:** Because Clifford conjugation introduces $\pm 1, \pm i$ phases and single-qubit reset adjoints multiply Pauli operators by Bloch coordinates $\alpha \in [-1, 1]$, the condition $\Phi_b^\dagger(s) \in \hat{\mathsf{P}}_n \setminus \{\mathbb{I}\}$ (`main.tex:395, 403, 447`) is faithfully formalized as `IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix)` ($\exists s' \neq \mathbb{I},\, \exists c \neq 0,\, \Phi_b^\dagger(s) = c s'$).
