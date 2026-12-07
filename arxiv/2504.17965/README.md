# Quantum Fisher-Yates Shuffle (`arXiv:2504.17965`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 formalization of *Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of permutations* by Lennart Binkowski and Marvin Schwiering (`arXiv:2504.17965`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and `Cslib` (`Cslib.Quantum` and `Cslib.BitString`).

## Source & Attribution

- **Title**: *Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of permutations*
- **Author(s)**: Lennart Binkowski, Marvin Schwiering
- **Copyright**: Copyright © 2025 Lennart Binkowski, Marvin Schwiering (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17965 (`arXiv:2504.17965v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations live in `namespace Papers.arxiv_2504_17965` and are exported via `Papers/arxiv_2504_17965.lean`. Quantum circuits are constructed explicitly as executable `CircuitSchedule` values that compile to `Cslib.Quantum.Circuit` and evaluate on `Cslib.Quantum.Qubits` (unitary operators on $\mathbb{C}^{2^N}$). Disjoint-wire parallelism is enforced by `CircuitSchedule.IsValid`, and both exact gate counts (`gateCount`) and exact circuit depths (`cycleCount`) are proved directly on the compiled circuit schedules themselves rather than through separate surrogate formulas.

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Permutations.lean` | Recursive symmetric-group bijection (Lemma 1), prefix embeddings, and monotone factorizations. |
| `Binary.lean` | Binary bit-length `numBits`, bit vectors `natToBits`, Hamming weight `hammingWeight` (via `Cslib.BitString.weight`), and ascending set-bit positions `setBitPositions`. |
| `Gates.lean` | Single-, two-, and multi-controlled gates (`RY`, `RZ`, `C_0(H)`, `SWAP`, `C^c X`, `C^c SWAP`), basis-ket semantics, and exact decompositions `SWAP = 3 CX` and `C^c SWAP = 2 CX + C^{c+1}X`. |
| `Schedule.lean` | `PrimitiveOp`, `GateCosts`, `CircuitSchedule`, parallelism validity (`IsValid`), exact `gateCount` / `cycleCount`, and wire-embedding lemmas. |
| `StatePrep.lean` | Executable Shukla–Vedula (2024) uniform superposition circuit `shuklaVedulaSchedule` ($U_i$), correctness (`shuklaVedula_correct`), and exact power-of-2 and repaired non-power-of-2 gate/cycle counts (Eqs. (22)–(23)). |
| `OneHotPrep.lean` | Executable Barenco et al. (1997) one-hot uniform superposition circuit `oneHotPrepSchedule` ($V_i$), correctness (`oneHotPrep_correct`), and exact linear gate/cycle counts. |
| `Registers.lean` | Register widths, qubit counts (Eqs. (7)–(11) and Table II), composite tensor states (`tensorQubits` via `Cslib.Quantum.prodState`), inverted word states `permKet` (Eq. (1)), and orthonormal entangling ancilla states (`entanglingAncillaKet`, `oneHotEntanglingAncillaKet`). |
| `Disentangling.lean` | Parallel permutation initialization, Algorithm 5 ($B$) and Algorithm 3 ($A$), validity, Theorem 2 (Eq. (4)), Corollary 3 (Eq. (2)), and exact gate/cycle counts. |
| `Entangling.lean` | Parallel ancilla preparation, Algorithm 6 ($\tilde{B}$), Algorithm 4 ($\tilde{A}$), and Algorithm 7 ($C$), validity, Corollaries 4–6 (Eqs. (3), (5), (6)), and exact gate/cycle counts. |
| `OneHotDisentangling.lean` | One-hot disentangling variants $B_{\mathrm{oh}}$ and $A_{\mathrm{oh}}$: schedules, validity, exact correctness, and exact gate/cycle counts. |
| `OneHotEntangling.lean` | One-hot entangling variants $\tilde{B}_{\mathrm{oh}}$, $\tilde{A}_{\mathrm{oh}}$, and $C_{\mathrm{oh}}$: schedules, validity, exact correctness, and exact gate/cycle counts. |
| `ResourceCounts.lean` | Exact Eqs. (7)–(21) (with repaired Eqs. (20)–(21)), borrowed-ancilla $C^k X$ cost (`main.tex:614-624`), idle-qubit availability, and compiling counterexamples for `## Formalization Notes`. |
| `Asymptotics.lean` | Factorial ancilla bound (`main.tex:634-636`), $\Theta(n \log n)$ scaling (`main.tex:638`), all asymptotic entries of Table I and Table II, and a concrete joint-hypothesis non-vacuity witness (`nonvacuity_quantumFisherYates_witness`). |

## Mapping to `arXiv:2504.17965` (`main.tex`)

All declarations below are prefixed by `Papers.arxiv_2504_17965.`.

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Eq. (1) (`main.tex:195-197`), inverted word state $\lvert \sigma \rangle_{\mathrm{p}}$ | `permKet`, `permKet_eq_prodBlocksState` | Faithful |
| Lemma 1 (`main.tex:301-315`), bijection $\{0,\dots,i\} \times S_i \simeq S_{i+1}$ | `recursivePermMap_bijective`, `recursivePermEquiv`, `monotoneFactorEquiv` | Faithful |
| Algorithm 3 ($A$, `main.tex:246-260`) & Corollary 3 / Eq. (2) (`main.tex:201-203, 384-386`) | `disentanglingStatePrepSchedule`, `disentanglingStatePrepSchedule_isValid`, `corollary_disentanglingStatePrep_correct` | Faithful |
| Algorithm 4 ($\tilde{A}$, `main.tex:263-275`) & Corollary 6 / Eq. (3) (`main.tex:207-209, 399-401`) | `entanglingStatePrepSchedule`, `entanglingStatePrepSchedule_isValid`, `corollary_entanglingStatePrep_correct`, `orthonormal_entanglingAncillaKet` | Faithful |
| Algorithm 5 ($B$, `main.tex:322-337`) & Theorem 2 / Eq. (4) (`main.tex:217-222, 379-381, 763-828`) | `disentanglingShuffleSchedule`, `disentanglingShuffleSchedule_isValid`, `theorem_disentanglingShuffle_correct` | Faithful |
| Algorithm 6 ($\tilde{B}$, `main.tex:340-353`) & Corollary 4 / Eq. (5) (`main.tex:227-232, 389-391`) | `entanglingShuffleSchedule`, `entanglingShuffleSchedule_isValid`, `corollary_entanglingShuffle_correct`, `orthonormal_entanglingAncillaKet` | Faithful |
| Algorithm 7 ($C$, `main.tex:407-424`) & Corollary 5 / Eq. (6) (`main.tex:236-241, 394-396`) | `entanglingLightShuffleSchedule`, `entanglingLightShuffleSchedule_isValid`, `corollary_entanglingLightShuffle_correct` | Faithful (follows signature, caption, Corollary 5, and Eqs. (11)/(16)/(21) without the extraneous `H_p` init loop on `main.tex:410-412`) |
| `SWAP` and $C^c\text{SWAP}$ decompositions (`main.tex:480-481`) | `swapCircuit_matrix`, `multiCtrlSwapCircuit_matrix`, `multiCtrlSwapSchedule` | Faithful |
| Eqs. (7)–(11) (`main.tex:442-470`), exact qubit counts | `eq7_disentanglingStatePrep_qubitCount` through `eq11_entanglingLightShuffle_qubitCount` | Faithful |
| Eqs. (12)–(16) (`main.tex:484-522`), exact gate counts | `eq12_disentanglingStatePrep_gateCount` through `eq16_entanglingLightShuffle_gateCount` | Faithful |
| Eqs. (17)–(19) (`main.tex:535-563`), exact cycle counts of $A, \tilde{A}, B$ | `eq17_disentanglingStatePrep_cycleCount`, `eq18_entanglingStatePrep_cycleCount`, `eq19_disentanglingShuffle_cycleCount` | Faithful (for $n \ge 2$; full `if 2 ≤ n` formulas proved in `Disentangling.lean` / `Entangling.lean`) |
| Eqs. (20)–(21) (`main.tex:566-580`), cycle counts of $\tilde{B}, C$ | `eq20_entanglingShuffle_cycleCount_repaired`, `eq21_entanglingLightShuffle_cycleCount_repaired` | Repaired (see Note 1) |
| Shukla–Vedula $U_i$ (`main.tex:371-373, 585-603`), power-of-2 & Eqs. (22)–(23) | `shuklaVedulaSchedule`, `shuklaVedula_correct`, `shuklaVedula_gateCount_pow_two`, `shuklaVedula_cycleCount_pow_two`, `shuklaVedula_gateCount_non_pow_two`, `shuklaVedula_cycleCount_non_pow_two` | Repaired (see Note 2) |
| Borrowed-ancilla $C^k X$ decomposition (`main.tex:614-624`) | `toffoliGateCost`, `borrowedMcxGateCost`, `borrowedMcxGateCost_eq_of_ge_three`, `borrowedMcxGateCost_le_linear`, `borrowedGateCosts`, `borrowedAncilla_available` | Faithful |
| Ancilla factorial & $\Theta(n \log n)$ bounds (`main.tex:634-640`) | `entanglingAncillaQubits_le_factorial_bound`, `entanglingAncillaQubits_isBigO`, `entanglingAncillaQubits_lower_isBigO`, `table1_ATilde_qubitCount_lower_isBigO` | Faithful |
| Table I (`main.tex:658-671`), binary asymptotic scaling | `table1_{A,ATilde,B,BTilde,C,U}_{qubit,gate,cycle}Count_isBigO`, `hammingWeight_isBigO_log`, `borrowedMcxGateCost_isBigO` | Faithful |
| One-hot constructions $V_i$ & $A_{\mathrm{oh}}, \tilde{A}_{\mathrm{oh}}, B_{\mathrm{oh}}, \tilde{B}_{\mathrm{oh}}, C_{\mathrm{oh}}$ (`main.tex:403-404, 691-703`) | `oneHotPrepSchedule`, `oneHotPrep_correct`, `oneHotDisentanglingShuffle_correct`, `oneHotDisentanglingStatePrep_correct`, `oneHotEntanglingShuffle_correct`, `oneHotEntanglingStatePrep_correct`, `oneHotEntanglingLightShuffle_correct`, `oneHot_qubitCounts` | Faithful |
| Table II (`main.tex:674-687`), one-hot asymptotic scaling | `table2_{AOH,ATildeOH,BOH,BTildeOH,COH,V}_{qubit,gate,cycle}Count_isBigO` | Faithful |
| Joint-hypothesis non-vacuity witness (`n = 3, m = 2`) | `witnessDataState`, `nonvacuity_quantumFisherYates_witness` | Verified |

## Formalization Notes

During formalization of `arXiv:2504.17965` (`main.tex`), two minor formula discrepancies were identified in the compiled resource-analysis equations. Neither affects the main correctness theorems or asymptotic scalings in Tables I and II; each is repaired in Lean with compiling counterexample witnesses under standard Lean axioms.

1. **Control count in printed Eqs. (20)–(21) (`main.tex:566-580`, `arXiv:2504.17965`)**:
   In Section IV.3, the printed cycle-count formulas for $\tilde{B}$ (Eq. (20), `main.tex:568-570`) and $C$ (Eq. (21), `main.tex:578`) write $\mathbf{C}(\mathtt{C}^{\lvert i \rvert_{\mathrm{bin}}}\mathtt{X})$ rather than $\mathbf{C}(\mathtt{C}^{\lvert i \rvert_{\mathrm{bin}} + 1}\mathtt{X})$. However, each controlled subregister swap in iteration $i$ is controlled on the $\lvert i \rvert_{\mathrm{bin}}$ ancilla qubits of $\mathcal{H}_{\mathrm{a}:i}$ and decomposes via $\mathtt{C}^c \mathtt{SWAP} = 2\,\mathtt{CX} + \mathtt{C}^{c+1}\mathtt{X}$ (`main.tex:480-481`, `multiCtrlSwapCircuit_matrix`), matching Eq. (15) (`main.tex:515`), Eq. (16) (`main.tex:521`), and Eq. (18) (`main.tex:550`). Under the paper's borrowed-ancilla cost profile `borrowedGateCosts unitGateCosts` at $n = 2, m = 1$, the printed formulas strictly undercount the actual schedules (`7 + C(U_1)` vs. `35 + C(U_1)` for $\tilde{B}$, and `3 + C(U_1)` vs. `17 + C(U_1)` for $C$), as verified by:
   - `Papers.arxiv_2504_17965.counterexample_entanglingShuffleCycleCount_printed`
   - `Papers.arxiv_2504_17965.counterexample_entanglingLightShuffleCycleCount_printed`

   The repaired cycle-count identities are proved in `Papers.arxiv_2504_17965.eq20_entanglingShuffle_cycleCount_repaired` and `Papers.arxiv_2504_17965.eq21_entanglingLightShuffle_cycleCount_repaired`, and all Table I asymptotic bounds follow from them.

2. **Set-bit indexing and `CRY` coefficient in printed Eqs. (22)–(23) (`main.tex:589-603`, `arXiv:2504.17965`)**:
   When $i + 1$ is not a power of two, `main.tex:589` indexes the $\Delta(i+1)$ nonzero bit positions of $i + 1$ as $s_0, \dots, s_{\Delta(i+1)}$ (which lists $\Delta(i+1) + 1$ indices rather than $s_0, \dots, s_{\Delta(i+1)-1}$) and Eqs. (22)–(23) (`main.tex:593, 600`) print $(\Delta(i+1) - 1)\,\mathbf{G}(\mathtt{CRY})$ (resp. $\mathbf{C}(\mathtt{CRY})$) together with $\sum_{k=1}^{\Delta(i+1)} (s_k - s_{k-1})\,\mathbf{G}(\mathtt{CH})$. Following Shukla–Vedula (2024, Algorithm 1), the lowest two set bits $s_0, s_1$ use a single uncontrolled $\mathtt{RY}$ gate and each remaining set bit $s_2, \dots, s_{\Delta(i+1)-1}$ uses one $\mathtt{CRY}$ gate, giving $(\Delta(i+1) - 2)$ $\mathtt{CRY}$ gates and $\sum_{k=1}^{\Delta(i+1)-1} (s_k - s_{k-1})$ $\mathtt{CH}$ gates. At $i = 2$ ($i + 1 = 3 = 2^0 + 2^1$, $\Delta(3) = 2$), `setBitPositions 3` has length `2` and `shuklaVedulaSchedule 2` uses `0` $\mathtt{CRY}$ gates rather than $\Delta(3) - 1 = 1$, verified by:
   - `Papers.arxiv_2504_17965.counterexample_shuklaVedula_printed_cryCount`

   The exact repaired formulas are proved on the executable circuit `shuklaVedulaSchedule` in `Papers.arxiv_2504_17965.shuklaVedula_gateCount_non_pow_two` and `Papers.arxiv_2504_17965.shuklaVedula_cycleCount_non_pow_two`.

In addition, two typographical artifacts in `main.tex` are resolved directly by the surrounding definitions: the pseudocode listing of Algorithm 7 ($C(\mathcal{H}_{\mathrm{d}}, \mathcal{H}_{\mathrm{a}}, n)$, `main.tex:410-412`) retains the permutation-register initialization loop from Algorithm 6 even though $C$ has no $\mathcal{H}_{\mathrm{p}}$ register (per `main.tex:393, 408, 422, 469, 521, 577`), and the display on `main.tex:634` writes $\sum_{i=1}^n \lvert i \rvert_{\mathrm{bin}}$ on the left-hand side where the right-hand side and Eqs. (8), (10), (11) sum up to $n - 1$. Our formalization follows the intended definitions consistently throughout.

## Upstream Declarations Used

- **`Cslib.Quantum`**: `Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Circuit.eval`, `Circuit.mapWires`, `ket`, `prodState`, `hadamard`, `pauliX`, `cnot`.
- **`Cslib.BitString`**: `Cslib.BitString.weight` (used to define `hammingWeight`).
- **`Mathlib`**: `Equiv.Perm`, `Equiv.swap`, `Asymptotics.IsBigO`, `Orthonormal`, `Nat.clog`, `Nat.log`, `Real.log`, `Real.logb`, `Real.sqrt`, `EuclideanSpace`, `Matrix.unitaryGroup`.
