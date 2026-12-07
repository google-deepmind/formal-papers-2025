# The Quantum Approximate Optimization Algorithm Can Require Exponential Time to Optimize Linear Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Quantum Approximate Optimization Algorithm Can Require Exponential Time to Optimize Linear Functions* by Francisco Chicano, Zakaria Abdelmoiz Dahi, and Gabriel Luque (`arXiv:2505.06404`).

All formalized definitions, equations, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *The Quantum Approximate Optimization Algorithm Can Require Exponential Time to Optimize Linear Functions*
- **Author(s)**: Francisco Chicano, Zakaria Abdelmoiz Dahi, Gabriel Luque
- **Copyright**: Copyright © 2025 Francisco Chicano, Zakaria Abdelmoiz Dahi, Gabriel Luque (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06404 (`arXiv:2505.06404v2`); DOI: https://doi.org/10.1145/3712255.3734319
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, derivations, theorems, the exact depth-1 maximum probability characterization, the formal statement of Conjecture 1 (with proofs for `p ∈ {0, 1, 2}`), and the linear-time `n`-gate CNOT circuit of Figure 3 from `arXiv:2505.06404`. Section 3.1 (`subsec:empirical`, Tables 1 and 2, `main.tex:446-496`) reports numerical approximations produced by Wolfram `NMaximize` and is out of scope for formal proof.

### Module Structure

- `Papers/arxiv_2505_06404/Gates.lean`: single-qubit basis states `ketPlus`, `ketMinus`, matrix-exponential rotation gates `rxGate` (`e^{-i(θ/2)X}`) and `rzGate` (`e^{-i(θ/2)Z}`), explicit matrix entries, unitarity, group laws, and Pauli conjugation identities (Sections 2.1–2.2).
- `Papers/arxiv_2505_06404/Qaoa.lean`: `n`-qubit product states and operators on `Cslib.Quantum.Qubits n`, classical linear Ising objective (`linearIsingObjective`) and its unique sign-optimal assignment (`optSpinBit`), quantum mixer and problem Hamiltonians (`mixerHamiltonian`, `linearIsingHamiltonian`), QAOA evolution unitaries and state (`qaoaState`, `qaoaExpectedValue`, `qaoaOptProb`), exact tensor-product factorization (`linearQaoaState_eq_tensorState`, `qaoaOptProb_eq_prod`), 1-layer closed form (`singleQubitOptProb_one_eq`), continuity, periodicity, and the geometric distribution expected sample count (`geometric_expected_samples`) (Sections 2.3 and 3).
- `Papers/arxiv_2505_06404/ExponentialRuntime.lean`: repeated instances `repeatCoeffs` (`a^k`), Theorem 1 (`thm:exponential-qaoa-fixed-p`) in pointwise, uniform-bound, and commensurable oracle-optimal forms, compactness attainment on the parameter torus, and the irrational-coefficient counterexample (`irrationalCoeffs = ![1, √2]`).
- `Papers/arxiv_2505_06404/DepthOneAndTwo.lean`: Theorem 2 (`thm:qaoa-p1-linear`), exact cubic maximum characterization for `p = 1`, Theorem 3 (`thm:qaoa-p2-linear`), Conjecture 1 (`QaoaLinearConjecture` and `CommensurableQaoaLinearConjecture`), Figure 3's `n`-gate CNOT circuit (`linearIsingSignCircuit`), and joint non-vacuity witnesses for Theorem 1.
- `Papers/arxiv_2505_06404.lean`: package umbrella importing all four modules.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2505_06404` |
| :--- | :--- |
| Section 2.1 (`main.tex:103, 108`) | `exp_neg_I_smul_mem_unitaryGroup`, `tensorOp_mul`, `tensorOp_mulVec_tensorState` |
| Section 2.2 (`main.tex:120-187`) | `ketPlus`, `ketMinus`, `rxGate`, `rzGate`, `rxGate_apply`, `rzGate_apply`, `rxGate_mul`, `rzGate_mul`, `rxGate_mulVec_ketPlus` |
| Section 2.3 (`main.tex:208-233`) | `mixerHamiltonian`, `qaoaProblemUnitary`, `qaoaMixerUnitary`, `qaoaState`, `qaoaExpectedValue` |
| Eqs. `eqn:linear-ising`, `eqn:solution-linear` (`main.tex:257-262`) | `linearIsingObjective`, `optSpinBit`, `linearIsingObjective_le_opt`, `linearIsingObjective_eq_opt_iff`, `optSpinBit_of_pos` |
| Eqs. `eqn:psi-linear`, `eqn:prob_opt` (`main.tex:273-291`) | `qaoaProblemUnitary_linearIsing_eq_tensorOp`, `qaoaMixerUnitary_eq_tensorOp`, `linearQaoaState_eq_tensorState`, `qaoaOptProb_eq_prod`, `geometric_expected_samples` |
| Theorem 1 (`thm:exponential-qaoa-fixed-p`, `main.tex:298-325`) | `qaoaOptProb_repeatCoeffs`, `expectedSamples_repeatCoeffs_pointwise`, `exponential_runtime_of_uniform_bound`, `exponential_runtime_of_commensurable`, `nonvacuity_theorem1_p1`, `nonvacuity_theorem1_p2` |
| Theorem 2 (`thm:qaoa-p1-linear`, `main.tex:346-378`) | `qaoaOptProb_p1_lt_one`, `qaoaOptProb_p1_vec_lt_one`, `exponential_runtime_p1` |
| Depth-1 exact maximum (`main.tex:380-387`) | `qaoaOptProb_p1_max_cubic` |
| Theorem 3 (`thm:qaoa-p2-linear`, `main.tex:395-437`) | `qaoaOptProb_p2_lt_one`, `qaoaOptProb_p2_vec_lt_one`, `exponential_runtime_p2` |
| Conjecture 1 (`conjecture`, `main.tex:441-444, 505`) | `QaoaLinearConjecture`, `CommensurableQaoaLinearConjecture`, `qaoaLinearConjecture_zero`, `qaoaLinearConjecture_one`, `qaoaLinearConjecture_two`, `exponential_runtime_of_commensurableConjecture` |
| Figure 3 (`fig:solving-linear`, `main.tex:507-528`) | `linearIsingSignCircuit`, `linearIsingSignCircuit_length`, `linearIsingSignCircuit_isOver_cnot`, `linearIsingSignCircuit_run`, `linearIsingSignCircuit_measure_opt` |

## Upstream Reuse

The formalization builds directly on canonical carriers and theorems from `CslibFrontier` and `Mathlib`:

- `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.Gate.cnot` (`CslibFrontier.Foundations.Quantum.Measurement`, `CslibFrontier.Computability.Circuit.Quantum.Basic`)
- `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow` (`CslibFrontier.Foundations.Quantum.Pauli`, `CslibFrontier.Foundations.Quantum.PauliTwirl`)
- `Cslib.BitString.signVal` (`CslibFrontier.Foundations.Data.BitString.Sign`)
- `NormedSpace.exp`, `Matrix.exp_diagonal`, `Matrix.exp_conj`, `Matrix.exp_add_of_commute`, `Matrix.unitaryGroup` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`, `Mathlib.LinearAlgebra.UnitaryGroup`)
- `AddSubgroup.dense_or_isCyclic`, `irrational_sqrt_two` (`Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete`, `Mathlib.NumberTheory.Real.Irrational`)

## Formalization Notes

1. **Quantifier order for incommensurable real coefficients in Theorem 1 (`thm:exponential-qaoa-fixed-p`, `main.tex:298-325`, `arXiv:2505.06404`)**:
   - The power identity `Pr_opt(a^k, γ, β) = (Pr_opt(a, γ, β))^k` (`qaoaOptProb_repeatCoeffs`, `main.tex:315`) and the pointwise expected-samples identity `T(a^k) = (Pr_opt(a, γ, β)^{-1/m})^n` (`expectedSamples_repeatCoeffs_pointwise`, `main.tex:322`) hold as written for every fixed `(γ, β)` with `0 < Pr_opt(a, γ, β) < 1`.
   - Under the oracle model (`main.tex:269, 305`), where `(γ, β)` may be chosen optimally for each instance `a^k`, the pointwise hypothesis `∀ γ β, Pr_opt(a, γ, β) < 1` on an arbitrary vector `a` of positive real numbers does not by itself imply `sup_{γ, β} Pr_opt(a, γ, β) < 1`. Specifically, for `p = 1` and `a = (1, √2)` (`irrationalCoeffs`), all entries are strictly positive (`irrationalCoeffs_pos`) and `Pr_opt(a, γ, β) < 1` for all `γ, β : Fin 1 → ℝ` (`qaoaOptProb_irrationalCoeffs_lt_one`), yet by density of `ℤ + √2 · ℤ` in `ℝ`, for every `k : ℕ` and `ε > 0` there exist parameters `(γ, β)` with `Pr_opt(a^k, γ, β) > 1 - ε` (`qaoaOptProb_repeatCoeffs_irrationalCoeffs_sup_one`), so no exponential lower bound `B^(2k)` (`B > 1`) holds uniformly for `a^k` (`not_exponential_runtime_repeatCoeffs_irrationalCoeffs`).
   - **Sharp repair**: Assuming either a uniform upper bound `∃ q < 1, ∀ γ β, Pr_opt(a, γ, β) ≤ q` (`exponential_runtime_of_uniform_bound`, with exact base `q^(-1/m)` in `exponential_runtime_of_uniform_bound_exact`) or commensurability `IsCommensurable a` (`∃ c > 0, ∀ j, ∃ r : ℤ, a j = r * c` — satisfied by all rational and integer vectors, including `(1, 2)` and `(1, 2, 3)`) guarantees by continuity and periodicity on a compact box that the global maximum is attained (`exists_max_qaoaOptProb_of_commensurable`), yielding the exponential oracle-optimal runtime lower bound (`exponential_runtime_of_commensurable`). Both Theorem 2 (`exponential_runtime_p1`) and Theorem 3 (`exponential_runtime_p2`) invoke this commensurable form unconditionally.

2. **Proof details in Theorem 3 (`thm:qaoa-p2-linear`, `main.tex:395-437`, `arXiv:2505.06404`)**:
   - At `main.tex:418`, the phase identity is `⟨0| RZ(2 γ₂) = e^{-i γ₂} ⟨0|` (the paper writes `e^{i γ₂}`), which leaves the modulus unchanged.
   - At `main.tex:428`, in the subcase `2 γ₁ = (2 m + 1) π` (e.g. `γ₁ = π / 2`), the first qubit enters layer 2 in state `|-⟩` while the second qubit enters layer 2 in state `|+⟩` (since `4 · (π / 2) = 2 π` gives `RZ(2 π) = -I`). Rather than reducing identically to `Pr_opt((1, 2), γ₂, β₂)`, the two equations yield `sin(2 β₂) sin(2 γ₂) = -1` and `sin(2 β₂) sin(4 γ₂) = 1`, which still gives an immediate contradiction because `|sin(2 γ₂)| = 1` forces `cos(2 γ₂) = 0` and hence `sin(4 γ₂) = 0`. Both cases are proved in full in `qaoaOptProb_p2_lt_one`.
