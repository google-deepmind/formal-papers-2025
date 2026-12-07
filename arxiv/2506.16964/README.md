# Space-Time Tradeoff for Sparse Quantum State Preparation (`arXiv:2506.16964v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of *Space-time tradeoff for sparse quantum state preparation* by Jingquan Luo, Guanzhong Li, and Lvzhou Li (`arXiv:2506.16964v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Space-time tradeoff for sparse quantum state preparation*
- **Author(s)**: Jingquan Luo, Guanzhong Li, Lvzhou Li
- **Copyright**: Copyright © 2025 Jingquan Luo, Guanzhong Li, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16964v1 (`arXiv:2506.16964v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`; see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, lemmas, algorithm constructions, examples, and the main theorem in `main.tex` (`arXiv:2506.16964v1`) are formalized inside `namespace Papers.arxiv_2506_16964` on top of the canonical quantum circuit model in `CslibFrontier.Computability.Circuit.Quantum` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Circuit.IsOver`, `Cslib.Quantum.embedState`, `Cslib.Quantum.blockEmb`).

- **Circuit model & exact depth (`Defs.lean`)**: Elementary circuits (`IsElementary`) consist of arbitrary single-qubit unitaries and two-qubit `CNOT` gates (`Cslib.Quantum.Gate.cnot`). Circuit depth (`circuitDepth`) is defined via ASAP wire-level scheduling and proved equivalent to the existence of a valid parallel layer schedule (`circuitDepth_le_iff_validSchedule`).
- **Cited circuit primitives proved from scratch**: Lemmas 2–5 (parallel parity CNOTs, arbitrary- and zero-target fanout, multi-controlled Toffoli with one ancilla in $O(\log n)$ depth and with zero ancillas in $O(\log^2 n)$ depth, and unary-to-binary conversion) as well as Step 1 general ancilla-assisted quantum state preparation (`generalQSP_exists`) are all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **No divisibility restriction in Theorem 1 / Theorem 9**: While Definition 1 (`nrUnaryEncode`), Lemma 6 (`phase1_exists`), and Lemma 8 (`u2nr_exists`) match the paper's `r ∣ n` statements verbatim, the full pipeline (`sparsePrepParam_exists`) and Theorem 1 / Theorem 9 (`sparseStatePrep_tradeoff`) handle arbitrary $1 \le r \le n$ directly via a padding-free remainder block (`nrUnaryEncodeGen`, `nrUnaryLen_le`) without losing qubit budget.
- **Edge case $d = 1$**: In Theorem 1 / Theorem 9 (`sparseStatePrep_tradeoff`), the standing parameters $n \ge 1$, $d \ge 2$, and $m \ge 6n$ ensure $\log_2 d \ge 1$ and $\log_2(m/n) > 2$ in the explicit size and depth bounds. The degenerate $1$-sparse case ($d = 1$) is covered separately by the companion theorem `sparseStatePrep_d_eq_one` (size $\le n + 1$, depth $\le 2$, for any $m \ge 0$ clean ancillas).

## Coverage Map (`main.tex` to Lean 4)

The paper's LaTeX source uses a shared counter for theorems and lemmas (`Theorem 1`, `Lemmas 2–8`, and `Theorem 9` as the restatement of `Theorem 1` in Section 3.2), with separate counters for definitions (`Definition 1`), algorithms (`Algorithm 1`), and examples (`Examples 1–3`).

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2506_16964.*`) | Module |
| :--- | :--- | :--- |
| Elementary gate set, size, depth (Section 1) | `elementaryGateSet`, `IsElementary`, `circuitSize`, `circuitDepth`, `circuitDepth_le_iff_validSchedule` | `Defs.lean` |
| Exact SQSP specification, Eq. (2) (Section 1) | `SparseState`, `SparseState.toQubits`, `SparseState.norm_toQubits`, `PreparesWithAncillas` | `Defs.lean` |
| **Theorem 1** (Section 1.1) | `sparseStatePrep_tradeoff` (and `d = 1` companion `sparseStatePrep_d_eq_one`) | `Main.lean` |
| **Lemma 2** (Section 2, parallel parity CNOTs) | `parallelCnot_exists` | `Prelims.lean` |
| **Lemma 3** (Section 2, fanout gates) | `fanout_exists`, `fanout_zero_exists` | `Prelims.lean` |
| **Lemma 4** (Section 2, multi-controlled Toffoli, 1 ancilla) | `toffoli_oneAncilla_exists` | `Toffoli.lean` |
| **Lemma 4** (Section 2, multi-controlled Toffoli, 0 ancillas) | `toffoli_zeroAncilla_exists` | `ToffoliZeroAncilla.lean` |
| **Lemma 5** (Section 2, unary-to-binary conversion) | `unaryToBinary_exists` | `UnaryToBinary.lean` |
| Step 1 general QSP with ancillas (Section 3.1) | `generalQSP_exists` | `GeneralQSP.lean` |
| **Definition 1** (Section 3.1, `(n, r)`-unary encoding) | `nrUnaryEncode` (plus general `nrUnaryEncodeGen`, `nrUnaryLen`, `nrUnaryLen_le`) | `Defs.lean` |
| **Example 1** (Section 3.1) | `example1_nrUnaryEncode` | `Examples.lean` |
| **Lemma 6** & **Algorithm 1** (Section 3.2, Phase 1) | `phase1BlocksOn`, `eval_phase1BlocksOn`, `phase1_exists` | `Phase1.lean` |
| **Example 2** & Table 1 (Section 3.2) | `example2_partition` | `Examples.lean` |
| **Lemma 7** (Sections 3.2 & 3.3, transfer circuit $\mathcal{C}_j^1$) | `encodeUnary_exists` | `EncodeUnary.lean` |
| **Lemma 8** (Sections 3.2 & 3.3, circuit $\mathcal{C}^2$) | `u2nr_exists` | `U2NR.lean` |
| **Example 3** (Section 3.2) | `example3_phase1_workflow` | `Examples.lean` |
| **Theorem 9** (Section 3.2, restatement & proof of Theorem 1; Phase 2 & 3-stage pipeline) | `phase2BlocksOn`, `eval_phase2BlocksOn`, `sparsePrepParam_exists`, `sparseStatePrep_tradeoff` | `Phase2.lean`, `Main.lean` |
| Non-vacuity witnesses across all regimes of **Theorem 1** | `witness_tradeoff_single_qubit`, `witness_tradeoff_bell`, `witness_tradeoff_ex1_large_ancilla`, `witness_d_eq_one` | `Examples.lean` |

## Module Structure

- `Papers/arxiv_2506_16964.lean`: Root re-export module for `Papers.arxiv_2506_16964`.
- `Papers/arxiv_2506_16964/Defs.lean`: Elementary gate set, ASAP depth and parallel schedule equivalence, unitary circuit adjoint (`dagger`), classical/diagonal action predicates, bit-string and `(n, r)`-unary encodings (**Definition 1**), `SparseState`, and `PreparesWithAncillas`.
- `Papers/arxiv_2506_16964/ElementaryGates.lean`: Placed single-qubit/CNOT gates, elementary decompositions of `cRy`/`cRz`/`cPhase`/`CZ`/`cRx`, and zero-ancilla small multi-controlled gates (`mcPhase`, `mcxSmall`, `ccxCircuit`, `mcRz`, `mcRx`).
- `Papers/arxiv_2506_16964/Prelims.lean`: Logarithmic-depth parity CNOT tree (**Lemma 2**) and fanout circuits (**Lemma 3**).
- `Papers/arxiv_2506_16964/UnaryToBinaryStepA.lean`, `UnaryToBinary.lean`: Linear-size, $O(n)$-depth unary-to-binary conversion (**Lemma 5**).
- `Papers/arxiv_2506_16964/Toffoli.lean`: Linear-size, $O(\log n)$-depth multi-controlled Toffoli with one clean ancilla (**Lemma 4, Part 1**).
- `Papers/arxiv_2506_16964/PrefixInc.lean`, `CleanInc.lean`, `ToffoliZeroAncilla.lean`: Clean parallel incrementers and linear-size, $O(\log^2 n)$-depth multi-controlled Toffoli with zero ancillas (**Lemma 4, Part 2**).
- `Papers/arxiv_2506_16964/GeneralQSPCore.lean`, `GeneralQSP.lean`: Ancilla-assisted general quantum state preparation (`generalQSP_exists`, Step 1 of Theorem 1 / Theorem 9).
- `Papers/arxiv_2506_16964/EncodeUnary.lean`: Prefix-controlled unary transfer circuit $\mathcal{C}_j^1$ (**Lemma 7**).
- `Papers/arxiv_2506_16964/U2NRCore.lean`, `U2NR.lean`: Unary-to-$(n,r)$-unary circuit $\mathcal{C}^2$ (**Lemma 8**).
- `Papers/arxiv_2506_16964/Phase1.lean`: Wire-parametric **Algorithm 1** and **Lemma 6** (`phase1_exists`).
- `Papers/arxiv_2506_16964/Phase2.lean`: Parallel unary-to-binary Phase 2 conversion and the full 3-stage parametric pipeline (`sparsePrepParam_exists`) supporting **Theorem 9**.
- `Papers/arxiv_2506_16964/Main.lean`: **Theorem 1** / **Theorem 9** (`sparseStatePrep_tradeoff`) and the $d = 1$ companion (`sparseStatePrep_d_eq_one`).
- `Papers/arxiv_2506_16964/Examples.lean`: **Examples 1–3** and concrete non-degenerate joint-hypothesis non-vacuity witnesses.

## Formalization Notes

- **Shared-counter numbering**: Because `main.tex` declares `\newtheorem{lemma}[theorem]{Lemma}`, the compiled preprint numbers its main results as **Theorem 1**, **Lemmas 2–8**, and **Theorem 9** (the restatement of Theorem 1 in Section 3.2). The coverage map and module documentation above follow this compiled numbering.
- **Complete parameter coverage**: `sparseStatePrep_tradeoff` proves the explicit tradeoff bounds with universal constants for all $n \ge 1$, $d \ge 2$, and $m \ge 6n$ without requiring $r \mid n$, while `sparseStatePrep_d_eq_one` handles the $d = 1$ case where $\log_2 d = 0$.
