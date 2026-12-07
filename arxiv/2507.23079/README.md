# A Classical-Quantum Adder with Constant Workspace and Linear Gates (`arXiv:2507.23079`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Craig Gidney, *"A Classical-Quantum Adder with Constant Workspace and Linear Gates"* (`arXiv:2507.23079`).

## Source & Attribution

- **Title**: *A Classical-Quantum Adder with Constant Workspace and Linear Gates*
- **Author(s)**: Craig Gidney
- **Copyright**: Copyright © 2025 Craig Gidney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23079 (`arXiv:2507.23079v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical identities, circuit constructions, exact Toffoli counts, workspace bounds, and coherent quantum superposition correctness proofs from `arXiv:2507.23079` directly over `Cslib.Quantum.Qubits`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.{not, pauliZ, hadamard, cnot, toffoli}` (from `CslibFrontier`), and `Cslib.Probability.PMF.uniformOfFintype` (from `Cslib`):

1. **Bitwise Arithmetic & Carry-Complement Symmetry (`BitArithmetic.lean`)**:
   2-adic bitwise identities, majority, ripple carries, and Equation `eq:carryneg` (`carry(~(x + d + c₀), d, c₀) = carry(x, d, c₀)`) in both integer and finite `n`-bit modular form (including the top carry-out `k = n`).
2. **Adaptive Quantum Circuits & Qubit Venting (`AdaptiveCircuit.lean`)**:
   Elementary `{X, Z, H, CNOT, Toffoli}` adaptive circuits with mid-circuit `X`-basis measurement and reset ("venting"), exact Born-rule outcome distributions and normalized post-measurement states, Figure 1 circuit notation equivalences, the phase-kickback identity `Z_q · CX_{c→q} · Z_q · CX_{c→q} = Z_c`, the `Z`-redundancy venting theorem, and a linearity bridge lifting basis-state actions to arbitrary unit superpositions.
3. **Carry-XOR & Phasing by Carries (`CarryXor.lean`)**:
   The Häner et al. / Gidney `m`-bit carry-XOR circuit (`fig:carry-xor`, `2m - 1` Toffolis for `m ≥ 1`, invariant under adding a control qubit) and interleaved classically controlled `Z`-mask single (`2m - 1` Toffolis) and double (`4m - 2` Toffolis) carry-phasing constructions, together with gated-`carry_in` variants (`+2` / `+4` Toffolis).
4. **Streaming Addition by Venting Carries (`StreamingAdder.lean`)**:
   The 2-clean-ancilla streaming vented adder (`fig:streaming-adder`, `n - 1` Toffolis, `n - 2` vented carries) with optional zero-Toffoli merged carry-XOR into `n - 2` dirty ancillae and the carry-out streaming variant (`n` Toffolis, `n - 1` vented carries) used in Section 2.4.
5. **2-Clean, `n - 2`-Dirty Adder (`Adder2CleanDirty.lean`)**:
   - **2 clean + `n - 2` dirty adder (`fig:add-2-clean-n-dirty`)**: `3n - 6` Toffolis for `n ≥ 3` (`≤ 3n` for all `n`), exact uniform measurement distribution, exact coherent modular addition on arbitrary unit superpositions, and exact restoration of all clean and dirty ancillae.
6. **3-Clean Constant-Workspace Adder & Controlled Variants (`Adder3Clean.lean`)**:
   - **3 clean, 0 dirty constant-workspace adder (`fig:add-3-clean`)**: `4n - 8 - n % 2` Toffolis for `n ≥ 5` (`n - 1` streaming + `3n - 7 - n % 2` carry-XORs; `≤ 4n` for all `n`), exact uniform measurement distribution, and exact coherent modular addition on arbitrary unit superpositions.
   - **Controlled adders (`fig:add-3-clean-controlled`) & `carry_in = 0` specialization**: zero additional Toffolis and zero additional workspace for `target ↦ (target + ctrl · d + carry_in) mod 2^n` and `target ↦ (target + ctrl · d) mod 2^n`, plus the gated-`carry_in` repair for `target ↦ (target + ctrl · (d + carry_in)) mod 2^n` (see `## Formalization Notes`).
   - **Joint non-vacuity witnesses**: explicit non-degenerate unit superpositions at `n = 6, d = 43` and `n = 9, d = 279`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2507_23079.BitArithmetic` | Section 2.1–2.2 bitwise identities, ripple carries, and Equation `eq:carryneg` |
| `Papers.arxiv_2507_23079.AdaptiveCircuit` | Adaptive `{X, Z, H, CNOT, Toffoli}` + `X`-venting semantics, Figure 1, phase kickback, venting theorem |
| `Papers.arxiv_2507_23079.CarryXor` | Section 2.3 carry-XOR (`fig:carry-xor`) and single/double carry-phasing constructions |
| `Papers.arxiv_2507_23079.StreamingAdder` | Section 2.2 streaming vented adder (`fig:streaming-adder`), merged carry-XOR, and carry-out variant |
| `Papers.arxiv_2507_23079.Adder2CleanDirty` | Section 2.3 2-clean + `(n - 2)`-dirty adder (`fig:add-2-clean-n-dirty`) and Figure 1 double parity-control |
| `Papers.arxiv_2507_23079.Adder3Clean` | Section 2.4 3-clean constant-workspace adder (`fig:add-3-clean`, `fig:add-3-clean-controlled`), witnesses |

## Source-to-Lean Correspondence

| Paper Location (`arXiv:2507.23079`) | Formalized Lean Declaration(s) |
| :--- | :--- |
| Section 2.1, Eqs. (1)–(5) (`main.tex:145-178`) | `int_testBit_eq_ediv_mod`, `int_xor_modEq_sum`, `int_lnot_eq_neg_one_xor`, `int_lnot_eq_neg_one_sub`, `maj_toNat_eq_div_two`, `carryInt_testBit_eq_carryBit` |
| Figure 1 (`main.tex:182-195`) | `evalGates_bitInvertedToffoli_ket`, `evalGates_parityControlToffoli_ket`, `evalGates_doubleParityControlToffoli_ket` |
| Section 2.2, Eqs. (6)–(7), `eq:carryneg` (`main.tex:202-230`) | `int_add_testBit_eq_xor`, `uncompute_input_bit`, `carryInt_compl_add`, `carryBit_compl_addBits` |
| Section 2.2, `Z`-redundant venting (`main.tex:232-236`) | `IsZRedundant`, `ventStep_zRedundant` |
| Figure 2, `fig:streaming-adder` (`main.tex:238-253`) | `StreamingWires.streamingAdder`, `toffoliCountAlong_streamingAdder`, `evalBranch_streamingAdder_ket` |
| Figure 3, `fig:carry-xor` & phase kickback (`main.tex:255-276`) | `evalGates_phaseKickback`, `CarryXorWires.carryXorGates`, `gateListToffoliCount_carryXorGates`, `evalGates_carryXorGates_ket` |
| Section 2.3, Figure 4, `fig:add-2-clean-n-dirty` (`main.tex:278-299`) | `Adder2CleanDirtyWires.adder2CleanDirty`, `card_cleanFinset`, `toffoliCountAlong_adder2CleanDirty_ungated`, `adder2CleanDirty_correct`, `adder2CleanDirty_nonvacuous_n6_d43` |
| Section 2.4, Figure 5, `fig:add-3-clean` (`main.tex:300-355`) | `Adder3CleanWires.adder3Clean`, `card_cleanFinset`, `toffoliCountAlong_adder3Clean_ungated`, `adder3Clean_correct` |
| Section 2.4, controlled & `carry_in` (`main.tex:314-325, 356-360`) | `controlled_adder3Clean_zero_overhead`, `bitsToNat_targetAddMap_zero_carryIn`, `offset279_bits`, `fig6_ungated_carryIn_counterexample`, `fig6_gated_controlled_adder3Clean_correct`, `adder3Clean_nonvacuous_n9_d279` |

## Formalization Notes

- **Controlled addition with an active quantum `carry_in` (`fig:add-3-clean-controlled`, `main.tex:321-322, 357-358`, `arXiv:2507.23079`)**:
  Section 2.4 (`main.tex:357-358`) explains that replacing every classical offset bit $d_k$ by $\mathrm{control} \cdot d_k$ controls an addition by a classical offset $d$ with zero additional Toffoli gates and zero additional workspace. Formalizing this substitution directly (`gateCtrl = none`, `ctrl = some c`) yields the exact unitary transformation $\mathrm{target} \mapsto (\mathrm{target} + \mathrm{control} \cdot d + \mathrm{carry}_{\mathrm{in}}) \bmod 2^n$ with identical Toffoli count (`Papers.arxiv_2507_23079.controlled_adder3Clean_zero_overhead`), and when `carry_in` is specialized to $0$ (removed as noted at `main.tex:360`), it realizes exact controlled classical-quantum addition $\mathrm{target} \mapsto (\mathrm{target} + \mathrm{control} \cdot d) \bmod 2^n$ (`Papers.arxiv_2507_23079.bitsToNat_targetAddMap_zero_carryIn`).

  In the caption of Figure 6 (`main.tex:321-322`), the transformation is written as $\mathrm{target} \mapsto (\mathrm{target} + \mathrm{control} \cdot (279 + \mathrm{carry}_{\mathrm{in}})) \bmod 2^n$ while describing only the substitution $d_k \mapsto \mathrm{control} \cdot d_k$. When $\mathrm{control} = 0$ and $\mathrm{carry}_{\mathrm{in}} = 1$, substituting only $d_k$ still adds $\mathrm{carry}_{\mathrm{in}} = 1$ into $\mathrm{target}$ (formally verified in `Papers.arxiv_2507_23079.fig6_ungated_carryIn_counterexample`, where $\mathrm{target} = 0$ maps to $1 \neq 0$). To realize the caption formula $\mathrm{target} \mapsto (\mathrm{target} + \mathrm{control} \cdot (d + \mathrm{carry}_{\mathrm{in}})) \bmod 2^n$ with an active quantum `carry_in`, gating `carry_in` by `control` in-place inside `clean0` at bit $0$ (via two Toffolis in the streaming bit-0 step and two Toffolis in each bottom carry-XOR) requires $0$ additional ancillae and only $+4$ Toffolis for the 2-clean adder (`3n - 2 ≤ 3n` for `n ≥ 3`) or $+6$ Toffolis for the 3-clean adder (`4n - 2 - n % 2 ≤ 4n` for `n ≥ 5`, giving `33` Toffolis at `n = 9`). Both the ungated zero-overhead controlled adders and the repaired gated-`carry_in` controlled adders are formalized and verified (`Papers.arxiv_2507_23079.fig6_gated_controlled_adder3Clean_correct`).
