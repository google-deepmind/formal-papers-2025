# Optimal Circuit Size for Fixed-Hamming-Weight Quantum States Preparation (`arXiv:2508.17197`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Jingquan Luo and Lvzhou Li, *Optimal Circuit Size for Fixed-Hamming-Weight Quantum States
Preparation* (`arXiv:2508.17197`).

This package formalizes the paper's elementary gate set (`X`, `CNOT`, `Toffoli`, `R_y`, `R_z`,
controlled-`R_y`, controlled-`R_z`), the `U3` gate factorization, fixed-Hamming-weight (HW-`k`)
quantum states, the Hamming tree construction (Algorithm 1), the ancilla-assisted preorder
synthesis procedure (Algorithm 2), and sharp boundary-repaired forms of Theorem 1 (together with
compiling counterexample theorems for the `k = n` and exact-phase `n = 0` boundary cases and the
angle assignment in Eq. (9); see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Optimal Circuit Size for Fixed-Hamming-Weight Quantum States Preparation*
- **Author(s)**: Jingquan Luo, Lvzhou Li
- **Copyright**: Copyright © 2025 Jingquan Luo, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17197 (`arXiv:2508.17197`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2508_17197` and are built directly on canonical
`CslibFrontier` and `Mathlib` quantum-circuit and bitstring carriers:
`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`,
`Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Circuit.run`, `Cslib.Quantum.Circuit.IsOver`,
`Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.toffoli`,
`Cslib.Quantum.Gate.controlled`, `Cslib.Quantum.embedState`, `Cslib.Quantum.ket`,
`Cslib.BitString.weight`, and `Cslib.BitString.weightLayer`.

- `Papers/arxiv_2508_17197.lean`: root entry module re-exporting all five submodules.
- `Papers/arxiv_2508_17197/Gates.lean`: `R_y`, `R_z`, and `U3` single-qubit unitaries, the exact
  factorization `U3(θ, φ, λ) = R_z(φ) R_y(θ) R_z(λ)` and its controlled counterpart, the gate set
  `hwkGateSet`, placed-gate evaluation lemmas, exact complex-amplitude splitting angles
  `splitAngles`, and `source_eq9_counterexample`.
- `Papers/arxiv_2508_17197/HammingTree.lean`: HW-`k` quantum states (`IsHWState`), suffix sets
  `ℬ_s^{n,k}` (`suffixStrings`), full binary tree counting (`FullBinaryTree`), and Algorithm 1
  (`buildHammingTree`) with leaf enumeration and node-count proofs.
- `Papers/arxiv_2508_17197/SubtreeSynthesis.lean`: `(n + max(0, n - 3))`-qubit register layout
  (`ancillaCount`, `totalQubits`, `workEmb`, `workWire`, `ancWire`, `ctrlWire`), target amplitudes
  `nodeAmp`, and recursive non-root synthesis (`statePrepSub`) with gate-set, size, and exact
  unitary action invariants.
- `Papers/arxiv_2508_17197/Synthesis.lean`: initialization loop (`initXRange`), root synthesis
  (`statePrepRoot`), boundary circuits (`zeroWeightCircuit`, `fullWeightCircuit`), and the unified
  circuit `hwkCircuit` with size bounds and exact state-preparation proof (`run_hwkCircuit`).
- `Papers/arxiv_2508_17197/MainTheorem.lean`: sharp Theorem 1 repairs
  (`exists_circuit_hwk_of_lt`, `exists_uniform_const_hwk_of_lt`, `exists_circuit_hwk_all`),
  up-to-phase `n = 0` preparation (`exists_circuit_hwk_up_to_phase_zero`), bounded-arity lower
  bound and boundary counterexamples (`circuit_size_lower_bound_allOnes`,
  `not_uniform_choose_bound_all`, `not_uniform_choose_bound_hwkGateSet`,
  `not_exact_phase_zero_qubits`), and non-degenerate witnesses (`witness_n3_k2`, `witness_n5_k2`).

## Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2508_17197.*`) |
| :--- | :--- |
| §1, Eq. (1) (`main.tex:127-130`): HW-`k` quantum state | `IsHWState`, `isHWState_iff_sum_ket`, `IsHWState.le_length` |
| §1, Eq. (2) (`main.tex:134-137`): `(n, k) = (3, 2)` example | `exampleState32`, `isHWState_exampleState32`, `witness_n3_k2` |
| §1.1 (`main.tex:164-165`): elementary gate set | `hwkGateSet`, `arity_le_three_of_mem_hwkGateSet` |
| §2.1, Eq. (3) (`main.tex:222-225`): suffix set `ℬ_s^{n,k}` | `suffixStrings`, `card_suffixStrings` |
| §2.2, Eqs. (4)–(6) (`main.tex:232-248`): `U3`, `R_y`, `R_z` and factorization | `gateRy`, `gateRz`, `gateU3`, `gateU3_eq_mul`, `controlled_gateU3_eq_mul`, `circuitU3`, `circuitControlledU3` |
| §2.3 (`main.tex:252-259`): full binary tree node-count relation | `FullBinaryTree`, `FullBinaryTree.internalCount_add_one_eq_leafCount` |
| §3, Algorithm 1 (`\label{alg:hamming_tree}`, `main.tex:296-317`) | `HammingNode`, `buildHammingSubtree`, `buildHammingTree`, `mem_leaves_buildHammingTree_iff`, `leaves_buildHammingTree_nodup`, `leafCount_buildHammingTree`, `internalCount_buildHammingTree` |
| §3, Eqs. (7)–(8) (`\label{equ:p0}`, `main.tex:376-385`) | `nodeAmp`, `nodeAmp_internal`, `nodeAmp_leaf` |
| §3, Eq. (9) (`\label{equ:thetaphilamda}`, `main.tex:386-390`) | `splitAngles`, `splitAngles_spec`, `source_eq9_counterexample` |
| §3, Algorithm 2 (`\label{alg:hwk_synthesis}`, `main.tex:513-561`) | `ancillaCount`, `ancillaCount_eq_max_int`, `statePrepSub`, `initXRange`, `statePrepRoot`, `hwkCircuit`, `isOver_hwkCircuit`, `length_hwkCircuit_le`, `length_hwkCircuit_le_of_lt`, `run_hwkCircuit` |
| §1.1 & §3, Theorem 1 (`\label{thm:hwk}`, `main.tex:157-159, 356-358`) | `exists_circuit_hwk_of_lt`, `exists_uniform_const_hwk_of_lt`, `exists_circuit_hwk_all`, `exists_circuit_hwk_up_to_phase_zero`, `circuit_size_lower_bound_allOnes`, `not_uniform_choose_bound_all`, `not_uniform_choose_bound_hwkGateSet`, `not_exact_phase_zero_qubits`, `witness_n5_k2` |

## Formalization Notes

1. **Boundary cases of Theorem 1 (`\label{thm:hwk}`, `main.tex:157-159` and restatement
   `main.tex:356-358`, `arXiv:2508.17197`)**:
   - *Case `k = n`*: The stated theorem quantifies over all integers `n` and `k` and asserts a
     circuit size of `O(choose n k)` using `max{0, n - 3}` ancillas. When `k = n`, however,
     `choose n n = 1`, whereas preparing `|1^n⟩` from `|0^n⟩` using gates of bounded arity `≤ r`
     (`r = 3` for `hwkGateSet`) requires touching every working qubit, forcing `n ≤ r * C.length`
     even up to arbitrary global phase and with arbitrarily many ancillas. In the proof's gate
     count (`main.tex:466-471`), the `choose n k - 1` internal-node steps are summed without
     accounting for the `k` initial `X` gates of Algorithm 2 lines 4–6 (`main.tex:522-524`). This
     obstruction is formalized under standard Lean axioms in
     `Papers.arxiv_2508_17197.circuit_size_lower_bound_allOnes`,
     `Papers.arxiv_2508_17197.not_uniform_choose_bound_all`, and
     `Papers.arxiv_2508_17197.not_uniform_choose_bound_hwkGateSet`.
   - *Case `n = 0, k = 0` (exact global phase)*: On `0` qubits, `(-1) • |()⟩` is a normalized
     HW-`0` state, while every circuit built from positive-arity gates is empty and maps `|()⟩` to
     `|()⟩` (`Papers.arxiv_2508_17197.not_exact_phase_zero_qubits`). Up to global phase, the
     empty circuit prepares every `0`-qubit HW-`0` state
     (`Papers.arxiv_2508_17197.exists_circuit_hwk_up_to_phase_zero`).
   - *Sharp repairs proved*: For every `k < n` (which implies `1 ≤ n` and `k ≤ choose n k`),
     exact preparation holds over `hwkGateSet` with `max{0, n - 3}` ancillas and circuit size at
     most `11 * choose n k` (`Papers.arxiv_2508_17197.exists_circuit_hwk_of_lt`,
     `Papers.arxiv_2508_17197.exists_uniform_const_hwk_of_lt`). Across the full non-trivial
     range `1 ≤ n` (for any `k`, where `IsHWState k ψ` implies `k ≤ n`), exact preparation holds
     over `hwkGateSet` with `max{0, n - 3}` ancillas and circuit size at most `10 * choose n k + k`
     (`Papers.arxiv_2508_17197.exists_circuit_hwk_all`), matching `O(choose n k)` for `k < n`
     and `n + 1` for `k = n`. Non-degenerate intended-domain witnesses are provided in
     `Papers.arxiv_2508_17197.witness_n3_k2` and `Papers.arxiv_2508_17197.witness_n5_k2`.

2. **Swapped `φ` and `λ` parameters in Eq. (9) (`\label{equ:thetaphilamda}`, `main.tex:386-390`,
   `arXiv:2508.17197`)**:
   - Under the matrix convention of Eq. (4) (`main.tex:232-238`),
     `U3(θ, φ, λ)|1⟩ = (-e^{i λ} sin(θ/2)) |0⟩ + (e^{i (φ + λ)} cos(θ/2)) |1⟩`. With the printed
     assignment `φ = arg(p₀) - π`, `λ = arg(p₁) - φ` (`main.tex:388-389`), the `|0⟩` phase becomes
     `-e^{i λ} = e^{i (arg(p₁) - arg(p₀))}` instead of `e^{i arg(p₀)}`. As witnessed under
     standard Lean axioms by `Papers.arxiv_2508_17197.source_eq9_counterexample`, taking
     `p₀ = i` and `p₁ = 1` yields `|0⟩`-amplitude `-i ≠ i`.
   - *Sharp repair proved*: Assigning `λ = arg(p₀) - π` and `φ = arg(p₁) - λ`
     (`Papers.arxiv_2508_17197.splitAngles`) yields `-e^{i λ} = e^{i arg(p₀)}` and
     `e^{i (φ + λ)} = e^{i arg(p₁)}`, recovering `(p₀, p₁)` exactly for all `p₀, p₁ ∈ ℂ`
     (`Papers.arxiv_2508_17197.splitAngles_spec`).
