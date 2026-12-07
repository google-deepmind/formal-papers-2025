# Integer Factoring with Unoperations (`arXiv:2510.08027`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 (`v4.36.0`) formalization of Paul Kohl, *Integer Factoring with Unoperations*
(`arXiv:2510.08027`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Integer Factoring with Unoperations*
- **Author(s)**: Paul Kohl
- **Copyright**: Copyright © 2025 Paul Kohl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08027 (`arXiv:2510.08027v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces the concept of an *unoperation* $\mathfrak{Un}(\hat{O})(\tilde{x}) :=
\{x \mid \hat{O}(x) = \tilde{x}\}$ and constructs explicit quantum circuits implementing:

1. Single-bit **full-unaddition** both as a 5-qubit circuit using $\mathrm{R_y}(2\arccos\sqrt{2/3})$,
   Hadamard, and multi-controlled gates and as an optimised 3-qubit $8 \times 8$ unitary gate
   (Eq. 10), proved equivalent on every ancilla-zero input state with exact Table 1 probabilities.
2. An $n$-bit $(2n + 1)$-qubit **quantum Ripple-Carry-Unadder (RCU)** built sequentially from
   the optimised 3-qubit full-unadder gate, proved to exhibit zero quantum interference and to
   produce strictly positive measurement probability on exactly the $2N + 1$ triples
   $(a, b, c_{\text{in}})$ satisfying $a + b + c_{\text{in}} = N$ (Eq. `eq:RCU`).
3. An $n$-bit $(n^2 + 3n)$-qubit **quantum unmultiplier** built from $n$ controlled $n$-bit RCU
   stages paired with $y$-qubit Quantum Feedback ($y$-QFB) and classical post-processing, proved
   sound and complete for every positive product $0 < p < 2^{2n}$ (recovering the full factor set
   $\mathfrak{Un}\times(N)$ whenever $0 < N < 2^n$) with $\mathcal{O}((\log N)^2)$ qubit count.

All quantum circuits, unitary gates, basis states, Born-rule measurement distributions, binary
bitstrings, and majority-carry primitives are built directly on the canonical upstream carriers
from `Cslib` and `CslibFrontier` (`Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit, ket, measure,
measureProb, unitaryEquiv, Circuit.mapWires, Gate.not, Gate.hadamard}`, `Cslib.BitString`,
`Cslib.BitString.binaryValue`, and `Cslib.Circuits.Boolean.maj3`). Empirical Qiskit Monte Carlo
simulation tables (`main.tex:319-374`, Tables 2–3, $10^9$ shots) are corroborated analytically by
the exact Born-rule probability theorems.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2510_08027` and are re-exported by
[`Papers/arxiv_2510_08027.lean`](Papers/arxiv_2510_08027/):

- [`Unoperations.lean`](Papers/arxiv_2510_08027/Unoperations.lean): unoperations `unop`, equivalence with functional
  inverses and unitary adjoints, `unadd` (with `unadd 3`), `unmul` (with `unmul 6`), MSB-first
  bitstring arithmetic (`msbVal`, `natToMsbBits`), 1-bit full-adder (including the counterexample
  to literal unweighted Eq. `eq:Full-Adder` and the sharp weighted specification), classical
  $n$-bit Ripple-Carry-Adder `rca`, and classical $n$-bit shift-and-add binary multiplier
  `classicalMultiplier`.
- [`FullUnadder.lean`](Papers/arxiv_2510_08027/FullUnadder.lean): full-unadder relation and Table 1 distribution,
  `ryMatrix` / `ryGate` and Eq. (7) $\mathrm{R_y}(2\arccos\sqrt{2/3})$, general multi-controlled
  gates `multiCtrlGate`, the 5-qubit circuit `fullUnadderCircuit5`, the optimised 3-qubit
  $8 \times 8$ unitary `optFullUnadderGate` (Eq. 10), and exact equivalence
  `fullUnadder5_equiv_optFullUnadder3`.
- [`RippleCarryUnadder.lean`](Papers/arxiv_2510_08027/RippleCarryUnadder.lean): the $(2n + 1)$-qubit RCU circuit
  `rcuCircuit`, exact zero-interference amplitude formula `rcuCircuit_run_apply`, exact support
  characterization `rcuCircuit_measure_pos_iff_zero_carry` (Eq. `eq:RCU`), probability sum `1`,
  exact support cardinality `2 * msbVal sum + 1`, and the 3-bit `sum = 6` Appendix A witness
  (`13` triples).
- [`UnmultiplierCircuit.lean`](Papers/arxiv_2510_08027/UnmultiplierCircuit.lean): the $(n^2 + 3n)$-qubit quantum
  unmultiplier circuit `unmultiplierCircuit` with controlled RCU stages and $y$-QFB, deterministic
  backward reconstruction `unmultReconstruct`, telescoping arithmetic identity
  `msbVal_unmultReconstruct`, and exact zero-interference amplitude and support characterization
  (`unmultiplierCircuit_run_apply`, `unmultiplierCircuit_measure_pos_iff`).
- [`Unmultiplier.lean`](Papers/arxiv_2510_08027/Unmultiplier.lean): literal and repaired classical post-processing
  (`PassesLiteralPostProcessing`, `PassesPostProcessing`), factor extraction `extractFactorPair`,
  soundness (`unmultiplier_sound`), completeness (`unmultiplier_complete`), exact factor-set
  recovery (`unmultiplier_decoded_support_eq`, `unmultiplier_recovers_unmul`), formalization-note
  counterexamples for literal Eq. (13) and $p = 0$, asymptotic $\mathcal{O}((\log N)^2)$ qubit
  bounds, and concrete $n = 3, p = 6$ and $n = 4, p = 15$ witnesses.

## Main Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2510_08027.*`) | Summary |
| :--- | :--- | :--- |
| Sec. 2.1, Eqs. (1)–(2) (`:125-143`) | `unop`, `unop_bijective_eq_singleton`, `unop_unitaryEquiv_eq_singleton`, `unop_unitaryMatrix_mulVec_eq_singleton` | Preimage definition of $\mathfrak{Un}(\hat{O})$ and singleton coincidence for bijections and unitaries |
| Sec. 2.2, Eq. (3) (`:145-153`) | `unadd`, `unadd_three`, `card_unaddFinset` | Unaddition on $\mathbb{N}_0$, $\mathfrak{Un}+(3) = \{(0,3),(1,2),(2,1),(3,0)\}$, cardinality $s + 1$ |
| Sec. 3.1, Eq. `eq:Full-Adder` (`:173-190`) | `fullAdder_literal_eq_counterexample`, `fullAdder_spec`, `rca_spec`, `rca_spec_zero_carry` | Counterexample to literal unweighted Eq. (4); sharp weighted full-adder and $n$-bit RCA correctness |
| Sec. 3.2, Tab. 1 (`:207-232`) | `fullUnadderRelation_iff_unop_fullAdder`, `fullUnadderTableProb` | 1-bit full-unadder relation and uniform Table 1 probability distribution |
| Sec. 3.2.1, Eqs. (6)–(7), Fig. 2 (`:235-262`) | `ryGate_unadderAngle_apply`, `fullUnadderCircuit5`, `fullUnadderCircuit5_measureProb` | Explicit $\mathrm{R_y}(2\arccos\sqrt{2/3})$ matrix and 5-qubit circuit matching Table 1 |
| Sec. 3.2.2, Eqs. (8)–(10) (`:264-306`) | `optFullUnadderMatrix_mem_unitaryGroup`, `optFullUnadderGate_measureProb`, `fullUnadder5_equiv_optFullUnadder3` | Unitarity of Eq. (10), Table 1 probabilities, and exact equivalence with the 5-qubit circuit |
| Sec. 3.3 & 3.4.2, Eq. `eq:RCU`, App. A Fig. 4 (`:202-206, :308-313, :377-382, :493-499`) | `rcuCircuit_run_apply`, `rcuCircuit_measure_pos_iff_zero_carry`, `rcuCircuit_measureProb_valid_eq_one`, `rcuCircuit_support_card`, `rcuCircuit_three_six_card` | Zero-interference RCU amplitudes, exact Eq. `eq:RCU` support, $2N + 1$ support cardinality, and $3$-bit $N = 6$ witness ($13$ triples) |
| Sec. 3.5 (`:384-406`) | `unmul`, `unmul_six`, `classicalMultiplier_spec` | Unmultiplication $\mathfrak{Un}\times$ and classical $n$-bit shift-and-add binary multiplier correctness |
| Sec. 3.6, Eqs. (11)–(13), App. A Fig. 5 (`:408-429, :501-507`) | `unmultiplierCircuit_measure_pos_iff`, `unmultiplier_sound`, `unmultiplier_complete`, `unmultiplier_decoded_support_eq`, `unmultiplier_recovers_unmul`, `unmultiplier_witness_three_six`, `unmultiplier_witness_four_fifteen` | Exact $(n^2 + 3n)$-qubit unmultiplier support, soundness/completeness for $0 < p < 2^{2n}$, full recovery of `unmul N` for $0 < N < 2^n$, and $p = 6, 15$ witnesses |
| Sec. 3.6, Eq. (13) & $p = 0$ notes (`:423, :428-429`) | `literalPostProcessing_forces_all_x_eq`, `literalPostProcessing_counterexample_three_six`, `unmultiplier_zero_deterministic`, `unmultiplier_zero_omits_nonzero_factor_pair` | Counterexamples and sharp scope boundaries for literal Eq. (13) and $p = 0$ |
| Abstract & Sec. 3.6 (`:88, :431-435`) | `unmultiplierQubits_isBigO_sq`, `unmultiplierQubits_clog_isBigO_log_sq`, `unmultiplierQubits_bitLen_isBigO_log_sq` | Exact $n^2 + 3n$ qubit count and $\mathcal{O}((\log N)^2)$ asymptotic complexity |

## Formalization Notes

During formalization of `arXiv:2510.08027`, three minor typographical or boundary-condition
omissions in the compiled manuscript were identified. Each is documented here with a compiling
standard-Lean-axioms counterexample and the corresponding sharp repaired statement used for all
downstream proofs:

1. **Carry weight in the 1-bit full-adder equation (`main.tex:181-183`, Eq. `eq:Full-Adder`,
   `arXiv:2510.08027`)**: The manuscript writes $a_i + b_i + c_{\text{in},i} = sum_i +
   c_{\text{out},i}$ without the binary weight $2$ on $c_{\text{out},i}$. Under the single-bit
   specification $a_i, b_i, c_{\text{in},i}, sum_i, c_{\text{out},i} \in \{0, 1\}$, this literal
   unweighted identity fails for $(a, b, c_{\text{in}}) = (1, 1, 0)$, where $a + b + c_{\text{in}}
   = 2$ while $sum + c_{\text{out}} = 0 + 1 = 1$. This is verified by
   `Papers.arxiv_2510_08027.fullAdder_literal_eq_counterexample`. The sharp weighted identity
   $a + b + c_{\text{in}} = sum + 2 \cdot c_{\text{out}}$ is proved in
   `Papers.arxiv_2510_08027.fullAdder_spec` and matches the paper's own Table 1
   (`tab:Full-UnadderTruthTable`, `main.tex:209-232`) and Eq. (10) unitary matrix.
2. **Symmetry of classical post-processing Eq. (13) (`main.tex:423`, `arXiv:2510.08027`)**:
   The third post-processing check is written asymmetrically as $(x_i = x_j) \lor (x_i = 0)$ for
   all $i \neq j$. Quantified over all ordered pairs $i \neq j$, whenever $x_j = 0$ and
   $x_i \neq 0$, the condition for $(i, j)$ fails, forcing all $n$ registers $x_i$ to be equal
   (`Papers.arxiv_2510_08027.literalPostProcessing_forces_all_x_eq`). On the paper's own running
   example $n = 3, p = 6$ (Appendix A, Fig. `fig:UnmultQCircuit`, `main.tex:410, 505`), equal
   registers $x_0 = x_1 = x_2$ force $(4 + 2 + 1) x_0 = 7 x_0 = 6$, which has no integer solution,
   so literal Eq. (13) rejects every positive-probability outcome
   (`Papers.arxiv_2510_08027.literalPostProcessing_counterexample_three_six`). Adding the
   symmetric disjunct $\lor (x_j = 0)$ yields `Papers.arxiv_2510_08027.PassesPostProcessing`
   (requiring all nonzero $x_i$ to agree on a single common factor $x$), under which exact
   soundness and completeness hold for every $0 < p < 2^{2n}$
   (`Papers.arxiv_2510_08027.unmultiplier_sound`,
   `Papers.arxiv_2510_08027.unmultiplier_complete`).
3. **Zero-product boundary case $p = 0$ (`main.tex:428-429`, `arXiv:2510.08027`)**:
   The text states that simulations for $p \in [0, 16[$ produce all factor pairs of $p$. For
   $p = 0$, every RCU stage receives input $(0, 0^n)$ and maps $|0\rangle|0^n\rangle|0^n\rangle$
   deterministically to itself, so `unmultiplierCircuit n` outputs the all-zero basis state with
   probability $1$ (`Papers.arxiv_2510_08027.unmultiplier_zero_deterministic`). Consequently, for
   any $n \ge 1$, the decoded output is solely $(0, 0)$ and omits valid $n$-bit factor pairs such
   as $(0, 1)$ (`Papers.arxiv_2510_08027.unmultiplier_zero_omits_nonzero_factor_pair`). For all
   strictly positive inputs $0 < p < 2^{2n}$, every $n$-bit factor pair is recovered
   (`Papers.arxiv_2510_08027.unmultiplier_decoded_support_eq`,
   `Papers.arxiv_2510_08027.unmultiplier_recovers_unmul`).
