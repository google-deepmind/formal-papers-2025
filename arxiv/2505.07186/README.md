# Reflexive Composition of Elementary State Machines, with an Application to the Reversal of Cellular Automata Rule 90

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Chris Salzberg and Hiroki Sayama, *Reflexive Composition of
Elementary State Machines, with an Application to the Reversal of Cellular Automata Rule 90*
(`arXiv:2505.07186`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Reflexive Composition of Elementary State Machines, with an Application to the Reversal of Cellular Automata Rule 90*
- **Author(s)**: Chris Salzberg, Hiroki Sayama
- **Copyright**: Copyright © 2025 Chris Salzberg, Hiroki Sayama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07186 (`arXiv:2505.07186v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Formalized Results

All mathematical definitions, enumerations, symmetry classifications, dynamical equivalences,
reversibility theorems, and Rule 90 reversal characterizations in the compiled source
(`main.tex`, `arXiv:2505.07186`) are formalized unconditionally
under standard Lean axioms inside `namespace Papers.arxiv_2505_07186`. Large-scale random-initial-condition plots (`400`-step and `2400`-step numerical renderings in Figs. 5, 8, 10, 14, 15) are empirical visualizations rather than formal claims and are outside the theorem scope.

| Source Section / Label | Key Lean Declarations (`Papers.arxiv_2505_07186.*`) |
| :--- | :--- |
| §2.1 Finite state machine (`main.tex:64-75`, Fig. 1) | `FSM`, `FSM.toFLTS` (bridging to `Cslib.FLTS`), `FSM.evolveState`, `FSM.evolveOutput`, `FSM.evolveState_eq_toFLTS_mtr`, `fig1_m45_single_fsm` |
| §2.2 8-bit naming scheme & symmetries (`main.tex:77-128`, Table 1, Fig. 2, Table 2) | `ElemFSM`, `elemFSMOfFin`, `card_elemFSM` (`= 256`), `m61_table`, `complement`, `mirror`, `compMirror`, `latticeStepState_complement`, `latticeStepState_mirror`, `trajectory_compMirror`, `card_fsmOrbit_le_four`, `card_elemFSM_orbits` (`= 76`), `card_eca_orbits` (`= 88`), `table2_orbits` |
| §2.3 Reflexive composition (`main.tex:130-198`, Eqs. (1)–(4), Figs. 3–4) | `pairOutput`, `pairStep`, `latticeMsg`, `latticeOutput`, `latticeStepUnrev`, `latticeStepState`, `visualRow`, `trajectory`, `latticeOutput_two`, `latticeStepState_two`, `extendBoundary`, `latticeStepState_extendBoundary`, `fig3_m45_two_cell`, `fig4_m45_five_cell` |
| §3.1 State-reporting vs. message-propagating (`main.tex:239-265`, Eq. (5)) | `IsInputIndependent`, `IsStateReporting`, `IsMessagePropagating`, `isMessagePropagating_iff_not_isInputIndependent`, `m45_isStateReporting`, `m61_isMessagePropagating`, `m0_not_stateReporting_and_not_messagePropagating`, `card_elemFSM_output_partition`, `latticeStepUnrev_succ_of_isInputIndependent` |
| §3.2 ECA equivalence, `M45` ↔ Rule 90, Sierpiński triangle & Table 2 ECAs (`main.tex:41, 218, 222, 267-291`, Figs. 6–7) | `ECA`, `ecaOfFin`, `ecaOfInputIndependent`, `inputIndependent_twoStep_interior_eq_eca`, `inputIndependent_extended_twoStep_eq_eca`, `m45_output_eq_last`, `m45_twoStep_eq_rule90`, `m45_even_trajectory_eq_rule90`, `m45_extended_twoStep_eq_rule90`, `m45_twoStep_null_eq_rule90_iff`, `rule90_iterate_singleOne_eq_sierpinski`, `m45_even_trajectory_sierpinski`, `table2_eca_rules`, `m7_twoStep_eq_rule128`, `m88_twoStep_eq_rule128`, `m218_twoStep_eq_rule254`, `m47_twoStep_eq_rule254`, `m210_twoStep_eq_rule90`, `m120_twoStep_eq_rule165`, `m135_twoStep_eq_rule165` |
| §3.3.1 `M44` reversible billiard-ball dynamics (`main.tex:297-316`, `409` fn., Fig. 8) | `m44_unrev_involutive`, `m44_step_invert_via_rev`, `m44_step_bijective`, `m44_trajectory_invert_via_rev`, `m44_iterate_invert_via_rev`, `m52_not_reverse_m44` |
| §3.3.2 `M61` substitution / binary-counter system (`main.tex:318-328`, Fig. 9) | `m61_latticeMsg_eq_true_iff`, `m61_latticeOutput_eq_true_iff`, `m61_centered_odd_trajectory`, `m61_centered_even_trajectory`, `m61_left_boundary_binary_counter` |
| §3.4 `M54` & `M60` Rule 90 reversal & state-message transposition (`main.tex:330-419`, Eqs. (6)–(7), Figs. 10–17) | `rule90Periodic_rowParity_eq_false`, `rule90Periodic_no_preimage_of_odd_weight`, `rule90Null_bijective_of_even`, `rule90Null_exists_preimage_odd_iff`, `m54_twoStep_interior_rule90`, `m54_twoStep_eq_rule90_preimage`, `m54_twoStep_iff_rule90_preimage`, `m54ReverseStep`, `m54ReverseStep_spec`, `m54ReverseStep_isSome_iff`, `m54ReverseStep_isSome_of_even`, `m54_extended_iff_boundary_constraints`, `m54_fig11_trajectory`, `m54_m60_differ_only_at_S1`, `m60_odd_visual_shift`, `m60_twoStep_eq_xor_m54`, `m60_twoStep_eq_m54_of_output_false`, `m60_virtualBoundary_eq_m54`, `m60_twoStep_iff_rule90_preimage`, `m60_extended_iff_boundary_constraints`, `transpose`, `transpose_m45_eq_m54`, `transpose_m54_eq_m45`, `transpose_m60_eq_m60`, `transpose_m44_eq_m52` |
| Joint non-vacuity witnesses | `joint_nonvacuity_witness` |

## Module Structure

- `Papers/arxiv_2505_07186.lean`: Root export module.
- `Papers/arxiv_2505_07186/Defs.lean`: Core `FSM`/`ElemFSM`/`ECA` carriers, 8-bit naming schemes,
  reflexive composition, virtual boundary extensions, row parity, output classifications, and
  concrete verifications of Figs. 1, 3, and 4.
- `Papers/arxiv_2505_07186/Symmetries.lean`: Complement/mirror symmetries, dynamical conjugacy,
  Burnside's lemma proofs of the 76 unique FSMs and 88 unique ECAs, Table 2 orbits, and
  state-message transposition.
- `Papers/arxiv_2505_07186/StateReporting.lean`: Locality and general 2-step ECA equivalence of
  input-independent FSMs, `M45` ↔ Rule 90 equivalence, Sierpiński triangle (Pascal's triangle mod
  2), and all eight Table 2 state-reporting ECA equivalences.
- `Papers/arxiv_2505_07186/MessagePropagating.lean`: Exact involution-based reversibility of `M44`,
  non-reversibility of its transpose `M52`, and exact binary-counter boundary dynamics of `M61`.
- `Papers/arxiv_2505_07186/Rule90Reversal.lean`: Periodic Rule 90 irreversibility on odd-weight
  configurations, null-boundary Rule 90 preimage characterizations, exact bijective Rule 90 reversal
  by `M54` and `M60`, boundary algorithm soundness and completeness, Fig. 11 verification, and joint
  non-vacuity witnesses.

## Formalization Notes

1. **Lattice indexing convention (`main.tex:170-187`, `arXiv:2505.07186`)**: Equations (3)–(4) write
   indices `0, ..., n` while referring to a lattice of `n` machines that reduces to Eqs. (1)–(2) at
   `n = 2`. In Lean we index an `n`-cell lattice canonically by `Fin n` (`0, ..., n - 1`), so that
   `n = 2` matches Eqs. (1)–(2) verbatim (`latticeOutput_two`, `latticeStepState_two`).
2. **State-reporting vs. message-propagating duality (`main.tex:241-256`, `arXiv:2505.07186`)**:
   Equation (5) defines a *state-reporting* machine as one whose output `φ_q(i) = O_q` is
   independent of `i` *and* unique for different states `q ∈ Q` (`IsStateReporting`), whereas the
   next paragraph defines *message-propagating* (`IsMessagePropagating`) as `∃ q, i₁, i₂, φ_q(i₁) ≠
   φ_q(i₂)`, calling it the negation of Eq. (5). Strictly speaking, `IsMessagePropagating` is the
   logical negation of input-independence (`IsInputIndependent`, proved in
   `isMessagePropagating_iff_not_isInputIndependent`). The 32 constant-output machines whose output
   is independent of both input and state (such as `M0`, witnessed in
   `m0_not_stateReporting_and_not_messagePropagating`) are neither injective state-reporting nor
   message-propagating (`card_elemFSM_output_partition` establishes the exact 32 / 32 / 192 split).
   The general 2-step ECA equivalence (`inputIndependent_twoStep_interior_eq_eca`) holds for all 64
   input-independent machines.
3. **Odd-step boundary input for `M45` (`main.tex:277-282`, `arXiv:2505.07186`)**: The formal
   boundary rule `i(t_even) = 0`, `i(t_odd) = o(t - 1)` reproduces null-boundary Rule 90 identically
   on all even steps (`m45_twoStep_eq_rule90`). However, the subsequent prose remark describing
   `o(t - 1)` as "equivalent to taking the sum modulo 2 of the previous row" does not hold for
   `M45`: because `M45` is state-reporting (`φ(i, q) = q`), its row output equals the last cell
   `q (Fin.last _)` (`m45_output_eq_last`), rather than the row XOR parity `rowParity q`. On the
   2-cell configuration `q = (S1, S0)`, `m45_output_ne_rowParity_and_breaks_rule90` verifies that
   `o(0) = 0 ≠ 1 = rowParity q` and that using `i(1) = rowParity q` fails to match Rule 90.
4. **`M54` vs. `M60` boundary-input comparison (`main.tex:360, 365`, Fig. 12, `arXiv:2505.07186`)**:
   Under arbitrary raw lattice inputs `(i₀, i₁)`, two steps of `M60` satisfy
   `q₂_M60(k) = o₀ ^^ q₂_M54(k)` (`m60_twoStep_eq_xor_m54`), so `M60` and `M54` agree identically
   under identical raw inputs whenever `o₀ = 0` (`m60_twoStep_eq_m54_of_output_false`, covering
   steps `t = 0, 2, 4` of Fig. 11/12), while feeding `M54`'s raw inputs `(i(6), i(7)) = (1, 1)`
   into `M60` at `t = 6` (`q = (0,0,0,1,1,0,0,0)`, where `o(6) = 1`) yields the bitwise complement
   rather than the Rule 90 preimage (`m60_raw_m54_inputs_ne_m54_fig11`). When the "same boundary
   conditions" are interpreted via the same virtual null-boundary states
   `[S0, q, S0] → [S0, q'', S0]` (`m54_extended_iff_boundary_constraints`,
   `m60_extended_iff_boundary_constraints`), the interior odd-step rule for `M60` is `i_odd = 0`
   with `o_odd = i_even`, under which `M60` produces *identical* even steps to `M54` for all lattice
   sizes and configurations and enumerates the exact same set of null-boundary Rule 90 preimages
   (`m60_virtualBoundary_eq_m54`, `m60_twoStep_iff_rule90_preimage`), with odd steps shifted one
   cell to the left (`m60_odd_visual_shift`).
