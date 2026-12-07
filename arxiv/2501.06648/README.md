# Quantum Circuits for Elementary Cellular Automata (`arXiv:2501.06648`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Dmytro Fedoriaka, *Quantum Circuits for Elementary Cellular Automata* (`arXiv:2501.06648`).

The formalization builds directly on the canonical quantum circuit model in `Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum.{Basic,Parallel}` and `CslibFrontier.Foundations.Quantum.Measurement`) and proves every claim of the paper — including full elementary `{1-qubit, CNOT}` circuit synthesis for the Section 3 reversibility lemma, all 22 explicit `O(N)` quantum circuits of Section 4 and Table 1, gate-count and gate-arity complexity bounds (Section 5.2), and the complete classification of all 256 Elementary Cellular Automata (ECA) rules for every lattice size $N \ge 4$ under both periodic and fixed boundary conditions (Sections 3 and 5.1).

## Source & Attribution

- **Title**: *Quantum Circuits for Elementary Cellular Automata*
- **Author(s)**: Dmytro Fedoriaka
- **Copyright**: Copyright © 2025 Dmytro Fedoriaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.06648 (`arXiv:2501.06648v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2501_06648.Defs` | §2 (`main.tex:69-85`), §4.6 symmetries | `BoundaryCondition`, `ruleBit`, `ecaStep`, `IsReversible`, `complementRule`, `mirrorRule`, `conjRule`, `UnitaryImplements`, `CircuitImplements`, `AllGatesArityLe`, `placeX`, `placeCnot`, `placeSwap`, `placeNegCtrlMultiCnot`, `allXCircuit`, `revCircuit` |
| `Papers.arxiv_2501_06648.ReversibilityLemma` | §3 Lemma (`main.tex:90-94`) | `IsElementaryGate`, `IsElementaryCircuit`, `unitaryImplements_iff_injective`, `elementaryCircuitImplements_iff_injective`, `circuitImplements_iff_injective`, `eca_circuitImplements_iff_isReversible` |
| `Papers.arxiv_2501_06648.CoreCircuits` | §4.1–§4.4 (`main.tex:128-191`) | `circuit170`, `circuit60`, `circuit90`, `circuit150`, correctness theorems, `O(N)` gate counts, arity `≤ 2` bounds |
| `Papers.arxiv_2501_06648.Rule166Circuit` | §4.5 (`main.tex:193-213`) | `circuit166`, `circuit166_implements`, `length_circuit166_of_odd` (`3 * N - 4`), `allGatesArityLe_circuit166`, `exists_gate_arity_eq_circuit166` (`⌊N/2⌋ + 2`) |
| `Papers.arxiv_2501_06648.AllRules` | §4.6, §5.2, Table 1 (`main.tex:215-229`, `259-263`, `294-324`) | `reversibleRuleSet` (`card = 22`), `rule166FamilySet` (`card = 8`), `boundedArityRuleSet` (`card = 14`), `IsTableReversible`, `ecaCircuit`, `circuit240_matrix_eq_star_circuit170`, `ecaCircuit_implements`, `ecaCircuit_length_le`, arity bounds, typographical-note witnesses |
| `Papers.arxiv_2501_06648.Classification` | §3, §5.1, Fig. 1 (`main.tex:100-110`, `234-256`, `327-419`) | `rule90_fixed_irreversible_of_odd`, `rule150_periodic_irreversible_of_mod_three`, `rule150_fixed_irreversible_of_mod_three_eq_two`, `rule166_periodic_irreversible_of_even`, `irreversible_of_not_mem_reversibleRuleSet`, `isReversible_iff_isTableReversible`, `circuitImplementable_iff_isTableReversible`, `mem_reversibleRuleSet_iff`, `card_irreversibleRules_eq_234`, `figure1a_rule170_n7_witness`–`figure1e_rule166_n9_witness` |

## Main Results Mapping

- **Definitions & Wolfram Code (§2, `main.tex:71-84`)**: `Papers.arxiv_2501_06648.ruleBit`, `wolframCode_eq`, `ecaStep`, `UnitaryImplements`, `CircuitImplements`.
- **Reversibility Lemma (§3, `main.tex:90-94`)**: `Papers.arxiv_2501_06648.unitaryImplements_iff_injective`, `circuitImplements_iff_injective`, `elementaryCircuitImplements_iff_injective` (synthesizing arbitrary permutations over $\{0,1\}^N$ using only 1-qubit gates and `Cslib.Quantum.Gate.cnot`), and `eca_circuitImplements_iff_isReversible`.
- **Core Circuits (§4.1–§4.5, `main.tex:128-213`)**:
  - Rule 170 (§4.1): `circuit170_implements`, `length_circuit170` (`N - 1`), `allGatesArityLe_circuit170`.
  - Rule 60 (§4.2): `circuit60_implements`, `length_circuit60` (`N - 1`), `allGatesArityLe_circuit60`.
  - Rule 90 (§4.3): `circuit90_implements` (fixed BC, even `N ≥ 2`), `length_circuit90_le`, `allGatesArityLe_circuit90`.
  - Rule 150 (§4.4): `circuit150_periodic_implements` (`N % 3 ≠ 0`), `circuit150_fixed_implements` (`N % 3 ≠ 2`), `length_circuit150_le`, `allGatesArityLe_circuit150`.
  - Rule 166 (§4.5): `circuit166_implements` (periodic BC, odd `N`), `length_circuit166_of_odd` (`3 * N - 4`), `allGatesArityLe_circuit166`, `exists_gate_arity_eq_circuit166` (`⌊N / 2⌋ + 2`).
- **All 22 Reversible Rules & Table 1 (§4.6, `main.tex:215-229`, `294-324`)**:
  - Compact Boolean formulas (`rule<r>_ruleBit`) and explicit circuits (`circuit<r>_implements`) for all 22 rules, unified by `Papers.arxiv_2501_06648.ecaCircuit_implements`.
  - Adjoint identity `Rev(U_{170}) = U_{170}†` (`main.tex:322`): `Papers.arxiv_2501_06648.circuit240_matrix_eq_star_circuit170`.
- **Complexity Bounds (§5.2 & §6, `main.tex:259-263`, `287`)**:
  - `Papers.arxiv_2501_06648.ecaCircuit_length_le`: every circuit has `≤ 6 * N` gates (`O(N)`).
  - `Papers.arxiv_2501_06648.ecaCircuit_arity_le_two_of_mem_boundedArityRuleSet` and `ecaCircuit_arity_le_three_of_mem_boundedArityRuleSet`: the 14 rules outside the Rule 166 family use only gates of arity `≤ 2` (hence `≤ 3`).
  - `Papers.arxiv_2501_06648.ecaCircuit_arity_le_of_mem_rule166FamilySet`: the 8 rules in the Rule 166 family use gates of arity `≤ ⌊N / 2⌋ + 2`.
- **Complete Irreversibility Classification (§3 & §5.1, `main.tex:100-110`, `234-256`)**:
  - The four explicit parametric families of §5.1: `rule90_fixed_irreversible_of_odd`, `rule150_periodic_irreversible_of_mod_three`, `rule150_fixed_irreversible_of_mod_three_eq_two`, `rule166_periodic_irreversible_of_even`.
  - Unconditional classification for **all** 256 rules and **all** $N \ge 4$ (strictly generalizing the paper's numerical check for $4 \le N \le 20$): `Papers.arxiv_2501_06648.isReversible_iff_isTableReversible`, `circuitImplementable_iff_isTableReversible`, `mem_reversibleRuleSet_iff`, and `card_irreversibleRules_eq_234`.
- **Figure 1 Concrete Witnesses (`main.tex:327-419`)**: `figure1a_rule170_n7_witness`, `figure1b_rule60_n7_witness`, `figure1c_rule90_n8_witness`, `figure1d_rule150_n7_witness`, `figure1e_rule166_n9_witness`.

## Formalization Notes

During formalization against `arXiv:2501.06648` (`main.tex`), we noted six minor typographical slips in the text and Table 1 — each resolved consistently with the paper's own circuit diagrams (Figure 1) and prose, and verified with compiling witness theorems under standard Lean axioms:

1. **Table 1, Rule 102 (`main.tex:310`)**: The circuit column prints $\mathrm{Rev}(U_{160})$, whereas Section 4.6 (`main.tex:221`) states $U_{102} = \mathrm{Rev}(U_{60})$. Rule 160 is irreversible under fixed boundary conditions for all $N \ge 2$ (`Papers.arxiv_2501_06648.rule160_fixed_not_injective`) and its spatial reversal disagrees with Rule 102 (`Papers.arxiv_2501_06648.rule102_ne_rev_rule160`). Our formalization implements `circuit102 := revCircuit (circuit60 N)` and proves `circuit102_implements`.
2. **Table 1, Rule 195 (`main.tex:319`)**: The formula column prints $a_{i-1} \oplus a_i \oplus a_{i+1}$ (the Rule 150 formula) instead of $a_{i-1} \oplus a_i \oplus 1$ (while the circuit column $X^{\otimes N} \cdot U_{60}$ is correct). `Papers.arxiv_2501_06648.rule195_ne_rule150_formula` witnesses that Rules 195 and 150 disagree on `(0, 0, 0)`, and `rule195_ruleBit` / `circuit195_implements` verify the exact formula and circuit.
3. **Section 4.3, Rule 90 loop indices (`main.tex:150, 152`)**: Step 1 prints $i = N-3, N-2, \dots, 1, 0$ (where $i = N-2$ places target qubit $q_{i+2} = q_N$ out of bounds; witnessed by `Papers.arxiv_2501_06648.rule90_step1_index_out_of_bounds`), and Step 2 prints $i = N-2, N-4, \dots, 2, 0$ (where $i = 0$ gives a degenerate self-target $\mathrm{CNOT}(q_0, q_0)$; witnessed by `Papers.arxiv_2501_06648.rule90_step2_zero_no_embedding`). Figure 1c (`main.tex:365-382`, $N = 8$) uses $i = N-3, N-4, \dots, 0$ in Step 1 and $i = N-2, N-4, \dots, 2$ in Step 2; `circuit90` follows Figure 1c and is proved exact in `circuit90_implements`.
4. **Section 4.5, Rule 166 Step 2 upper bound (`main.tex:206, 209`)**: Both Step 2 loops print $i = 0, 1, 2, \dots, \lfloor N/2 \rfloor$, whereas for odd $N$ the index $i = \lfloor N/2 \rfloor$ places $q_{2i+1} = q_N$ and $q_{2i+2} = q_{N+1}$ out of range (witnessed by `Papers.arxiv_2501_06648.rule166_step2_upper_out_of_bounds`). Figure 1e (`main.tex:400-418`, $N = 9$) uses $i = 0, \dots, \lfloor N/2 \rfloor - 1$ (4 gates in each loop); `circuit166` follows Figure 1e and is proved exact in `circuit166_implements`.
5. **Section 4.6, Rule 154 intermediate algebra (`main.tex:224-225`)**: The intermediate derivation swaps $a_i$ and $a_{i-1}$ inside the conjunction (yielding $a_{i+1} \oplus (a_i \cdot \overline{a_{i-1}})$, which is Rule 166 rather than Rule 154; witnessed by `Papers.arxiv_2501_06648.rule154_ne_rule166_at_100`), while both the Table 1 formula (`main.tex:314`) and the stated circuit $U_{154} = X^{\otimes N} \cdot U_{166} \cdot X^{\otimes N}$ are correct and verified by `rule154_ruleBit` and `circuit154_implements`.
6. **Section 5.1, count of irreversible rules (`main.tex:236`)**: The prose writes *"233 of 255 rules"* instead of 234 of 256 ($256 - 22 = 234$; matching Section 3 `main.tex:100`, *"22 of 256 rules"*). `Papers.arxiv_2501_06648.card_irreversibleRules_eq_234` verifies `(Finset.univ \ reversibleRuleSet).card = 234`.
