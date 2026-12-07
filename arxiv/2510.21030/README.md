# Overlapped-Repetition Shor Codes Achieving Fourfold Asymptotic Rate (`arXiv:2510.21030v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete formalization in Lean 4 of the paper *"Overlapped-repetition Shor codes achieving fourfold asymptotic rate"* by En-Jui Chang (`arXiv:2510.21030v2`).

## Source & Attribution

- **Title**: *Overlapped-repetition Shor codes achieving fourfold asymptotic rate*
- **Author(s)**: En-Jui Chang
- **Copyright**: Copyright © 2025 En-Jui Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21030 (`arXiv:2510.21030v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Scope

All definitions, constructions, parameter theorems, stabilizer weight distributions, asymptotic limits, syndrome tables, and further generalizations in `arXiv:2510.21030v2` are formalized under standard Lean axioms on canonical shared carriers: binary linear codes (`TauCeti.LinearCode (ZMod 2) ι`), CSS stabilizer codes (`QuantumCoding.CSSCode`), multi-qubit Pauli strings (`QuantumInformation.PauliString`), and multi-qubit Hilbert spaces (`QuantumInformation.QubitSpace n`):

1. **Multi-Qubit Pauli Algebra, Operational CSS Theory, and the General Shor Code (Sections I & II)**:
   - Single-qubit and multi-qubit Pauli relations (`pauliXMat_map_mul_pauliZMat_map`, `pauliXOp_comp_pauliZOp_same`, `commutatorOp_pauliXString_toOp_pauliZString_toOp_eq_zero_iff`) on `QuantumInformation.QubitSpace n` and `QuantumInformation.PauliString`.
   - Operational CSS distance (`cssPauliDistance_eq_dist`), automatic-repeat-request (ARQ) error detection up to weight $d - 1$ (`css_arq_detect_of_pauliWeight_lt_dist`, `css_arq_detect_cssCodespace`), and forward error correction (FEC) unique syndrome decoding up to weight $\lfloor (d - 1) / 2 \rfloor$ (`css_fec_correct_of_pauliWeight_le_half_dist_sub_one`, `css_fec_correct_cssCodespace`).
   - General $[[d^2, 1, d]]$ Shor CSS code (`shorCSS`, `shorCSSFin`) with nontrivial Hilbert codespace, logical dimension $1$, distance $d$, average stabilizer weight $4d / (d + 1) \le 4$ (`shorCSS_avgStabilizerWeight_eq`, `shorCSS_avgStabilizerWeight_le_four`), and grouped recovery rule count $(1 + d) 2^{d - 1} < 2^{d^2 - 1}$.

2. **The `[[9, 1, 3]]` Shor Code and Syndrome Tables (Section II.A, Tables I & II)**:
   - Complete formalization of the $[[9, 1, 3]]$ Shor code (`shor913CSS`) on `QuantumCoding.CSSCode (Fin 9) (Fin 2) (Fin 6)`: $8$ stabilizer generators of weights $6$ and $2$, average stabilizer weight $3$, grouped recovery rule count $16$ vs. $256$ syndrome patterns, all $27$ single-qubit error syndromes in Table I (`shor913Syndrome`, `shor913_table1_syndromes_injective`), and all $12$ weight-two $XZ$ and $YZ$ error syndromes in Table II (`shor913Table2Error`, `shor913_table2_syndromes_disjoint_table1`), demonstrating unique identifiability of non-overlapping weight-two errors beyond $\lfloor (d - 1) / 2 \rfloor = 1$.

3. **Classical Overlapped Repetition Codes (Section II.B)**:
   - Construction of the $[k(d - \ell) + \ell, k, d]_2$ overlapped repetition code (`overlappedRepetitionCode k d ℓ`) on `OverlapCoord k d ℓ := (Fin k × Fin (d - ℓ)) ⊕ Fin ℓ`.
   - Exact Hamming weight formulas for odd-weight and even-weight logical messages, proving that single logical bit flips have weight $d$, double logical bit flips have weight $2(d - \ell) \ge d$, and the code attains dimension $k$ and minimum Hamming distance $d$ for all $\ell \le \lfloor d / 2 \rfloor$ (with sharpness $d_{\mathrm{H}} = 2(d - \ell) < d$ when $\lfloor d / 2 \rfloor < \ell < d$ and $k \ge 2$).
   - Explicit $(k + 2)$-group parity-check matrix (`overlapParityCheckMatrix k d ℓ`) with $k(d - \ell - 1)$ unshared weight-$2$ checks, $\ell - 1$ shared weight-$2$ checks, and one weight-$(k + 1)$ crossing check, biased quantum CSS code interpretation (`overlappedBiasedZCSS`), asymptotic rate $1 / (d - \ell)$, and grouped syndrome complexity bound $k 2^{d - \ell - 1} + 2^{\ell - 1} + 2 < 2^{k(d - \ell - 1) + \ell}$.

4. **Three Quantum Overlapped-Repetition Shor Constructions and Comparison (Section III)**:
   - **Outer-code construction (Section III.A)**: `outerOverlappedShorCSS k d ℓ` with parameters $[[d(k(d - \ell) + \ell), k, d]]$ (Eq. (3)), exact stabilizer weight distribution, exact average stabilizer weight $W_{\mathrm{outer}}$ (Eq. (4)) converging to $4$, asymptotic code rate $1 / (d(d - \ell))$, $k = 1$ reduction to the $[[d^2, 1, d]]$ Shor code, and amplitude-damping parameter specialization $[[(w + 1)(w + k), k]]$ at $d = w + 1, \ell = w$.
   - **Inner-code construction (Section III.B)**: `innerOverlappedShorCSS k d ℓ` with parameters $[[((k + 1)d - 1)(d - \ell) + \ell, k, d]]$ (Eqs. (5)–(6)), qubit count difference $(d - 1)(d - 2\ell)$ relative to the outer construction, exact stabilizer weight distribution, repaired closed-form average stabilizer weight $W_{\mathrm{inner}}$ (Eq. (7); see `## Formalization Notes` below) converging to $4$, and asymptotic code rate $1 / (d(d - \ell))$.
   - **Both outer and inner overlapped construction (Section III.C)**: `bothOverlappedShorCSS k d ℓ` with parameters $[[k(d - \ell)^2 + \ell(d - \ell) + (d - 1)(d - \ell) + \ell, k, d]]$ (Eq. (8), specializing at $\ell = \lfloor d / 2 \rfloor$ to Eq. (1)), parity-dependent outer crossing stabilizer weight $w_k$ (Eq. (9)), asymptotic rate $1 / (d - \ell)^2$ (achieving $4 / d^2$ at $\ell = d / 2$ for even $d$, four times the Shor code rate), and average stabilizer weight $W_{\mathrm{both}} \to 4$ (Eq. (10)).
   - **Comparison (Section III.D, Table III)**: Exact verification of all Table III maximal-overlap formulas (`table3OuterQubits`, `table3InnerQubits`, `table3BothQubits`) and the $k = d = 12, \ell = 6$ specialization yielding a genuine commuting $[[540, 12, 12]]$ quantum CSS code with average stabilizer weight $1986 / 528 = 331 / 88 < 4$ ($\approx 3.76$) and rate improvement factors $1452 / 540 = 121 / 45 \approx 2.69$ and $2028 / 540 = 169 / 45 \approx 3.76$ over $12$ copies of the $[[121, 1, 11]]$ and $[[169, 1, 13]]$ surface codes.

5. **Further Code Constructions (Section IV)**:
   - **LDPC outer concatenation (Section IV.A)**: `ldpcOverlappedShorCSS H_out d ℓ` concatenating any classical $[n_{\mathrm{out}}, k, d]_2$ linear code (without requiring linearly independent check rows) with the overlapped inner layer to produce an $[[(n_{\mathrm{out}} + d - 1)(d - \ell) + \ell, k, d]]$ quantum CSS code (Eq. (11)) whose lifted $X$-stabilizers have weight at most $w(d - \ell)$ for even maximum parity-check weight $w$ and at most $w(d - \ell) + \ell$ for odd $w$, achieving asymptotic rate $1 / (d - \ell)$ (or $2 / d$ at $\ell = d / 2$ for even $d$) when $k / n \to 1$.
   - **Collective coherent error adapted constant-excitation design (Section IV.B)**: Complement dual-rail encoding (`dualRailMask`, `overlapDualRailMask`, `outerShorDualRailMask`, `constantExcitationOverlapCode`) maintaining fixed total excitation weight $N / 2$ across all codewords while preserving code size and distance $d$ with zero qubit overhead, and annihilating the collective coherent Hamiltonian $\sum_j Z_j$ (`collectiveCoherentZHamiltonian`) on the full quantum codespaces of all three Shor constructions (`collectiveCoherentZHamiltonian_outerOverlappedShorCSS` for even $d$; `collectiveCoherentZHamiltonian_innerOverlappedShorCSS` and `collectiveCoherentZHamiltonian_bothOverlappedShorCSS` for even $d - \ell$ and even $\ell$).
   - **Bosonic codes (Section IV.C)**: Block-excitation Fock occupation map (`singleModeBosonExcitation`, `bosonizeOverlapWord`) mapping $(k + 1)$-block overlapped-repetition codewords injectively to $(k + 1)$-mode oscillator Fock states with $\ell_1$ excitation distance equal to Hamming distance and at least $d$.

---

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Main Contents |
| :--- | :--- | :--- |
| Section I (lines 169–192) & Section II (lines 193–205) | [`Papers/arxiv_2510_21030/CSSPrelims.lean`](Papers/arxiv_2510_21030/CSSPrelims.lean) | Multi-qubit Pauli relations, operational CSS distance and ARQ/FEC bounds on `QuantumCoding.CSSCode`, general $[[d^2, 1, d]]$ Shor CSS code |
| Section II.A (lines 206–273, Tables I & II) | [`Papers/arxiv_2510_21030/Shor913.lean`](Papers/arxiv_2510_21030/Shor913.lean) | $[[9, 1, 3]]$ Shor CSS code (`shor913CSS`), average weight $3$, all $27$ Table I single-qubit syndromes, all $12$ Table II weight-two syndromes |
| Section II.B (, lines 274–287, Eq. (2)) | [`Papers/arxiv_2510_21030/OverlappedRepetition.lean`](Papers/arxiv_2510_21030/OverlappedRepetition.lean) | $[k(d - \ell) + \ell, k, d]_2$ overlapped repetition code, generator and $(k + 2)$-group parity-check matrices, distance $d$ and sharpness, biased quantum CSS code, grouped decoding complexity |
| Section III.A (, lines 292–322, Eqs. (3)–(4)) | [`Papers/arxiv_2510_21030/OuterOverlappedShor.lean`](Papers/arxiv_2510_21030/OuterOverlappedShor.lean) | Outer-overlapped Shor CSS code (`outerOverlappedShorCSS`), distance $d$, stabilizer weights, $W_{\mathrm{outer}} \to 4$, $k = 1$ reduction, amplitude-damping specialization |
| Section III.B (, lines 323–375, Eqs. (5)–(7)) | [`Papers/arxiv_2510_21030/InnerOverlappedShor.lean`](Papers/arxiv_2510_21030/InnerOverlappedShor.lean) | Inner-overlapped Shor CSS code (`innerOverlappedShorCSS`), $(d - 1)(d - 2\ell)$ qubit difference, distance $d$, repaired Eq. (7) $W_{\mathrm{inner}}$ and counterexample, $W_{\mathrm{inner}} \to 4$ |
| Section I Eq. (1) & Section III.C (, lines 377–416, Eqs. (8)–(10)) | [`Papers/arxiv_2510_21030/BothOverlappedShor.lean`](Papers/arxiv_2510_21030/BothOverlappedShor.lean) | Dual outer-and-inner overlapped Shor CSS code (`bothOverlappedShorCSS`), parity-dependent crossing weight $w_k$, fourfold asymptotic rate, $W_{\mathrm{both}} \to 4$ |
| Section III.D (, lines 421–441, Table III) & Section IV.B codespace instantiations | [`Papers/arxiv_2510_21030/Comparison.lean`](Papers/arxiv_2510_21030/Comparison.lean) | Table III maximal-overlap comparisons, $[[540, 12, 12]]$ benchmark vs. surface and BB codes, linearized codespace nontriviality witnesses, collective coherent immunity for outer/inner/both codespaces |
| Section IV.A (lines 444–454, Eq. (11)) | [`Papers/arxiv_2510_21030/LDPCOverlappedShor.lean`](Papers/arxiv_2510_21030/LDPCOverlappedShor.lean) | LDPC outer concatenation (`ldpcOverlappedShorCSS`), lifted $X$-check weight bounds, parameters $[[(n + d - 1)(d - \ell) + \ell, k, d]]$, asymptotic rate $1 / (d - \ell)$ and $2 / d$ |
| Section IV.B–IV.C (lines 455–480) | [`Papers/arxiv_2510_21030/ConstantExcitationAndBosonic.lean`](Papers/arxiv_2510_21030/ConstantExcitationAndBosonic.lean) | Constant-excitation dual-rail encoding, collective coherent $Z$-Hamiltonian annihilation on `QubitSpace`, multi-mode bosonic Fock codes |
| Root Umbrella | `Papers/arxiv_2510_21030.lean` | Re-exports all paper modules |

---

## Formalization Notes

### Subleading $O(1)$ Terms in Eq. (7) for $W_{\mathrm{inner}}$

- **Source location**: `main.tex` (Section III.B, lines 353–360, Eq. (7), `arXiv:2510.21030v2`).
- **Paper statement**: Line 353 specifies the exact stabilizer generator counts and weights for the inner-overlapped construction: $(kd + (d - 1))(d - \ell - 1) + \ell$ $Z$-stabilizers (one of weight $(k + 1)d$ and the remainder of weight $2$) and $(k + 1)(d - 1)$ $X$-stabilizers ($k(d - 1) + (d - 2)$ of weight $2(d - \ell)$ and one of weight $d$). Equation (7) then prints:
  $$W_{\mathrm{inner}} = \frac{(2(d-\ell)(2d-1)-d)\,k + 2(d-\ell)(2d-5) + 2d}{(d^2 - 1 - d\ell)\,k + (d-1)(d-\ell)\ell}.$$
- **Exact algebra**: Summing the exact generator weights and counts specified on line 353 yields total stabilizer weight
  $$\bigl(2(d - \ell)(2d - 1) - d\bigr)k + 2(d - \ell)(2d - 4) + 2d$$
  (factor $2d - 4$ rather than $2d - 5$ in the $k$-independent term) and total independent stabilizer count
  $$(d^2 - 1 - d\ell)k + (d - 1)(d - \ell) + \ell$$
  (matching $n - k = (((k + 1)d - 1)(d - \ell) + \ell) - k$, whereas Eq. (7) omits the $+$ sign before $\ell$). Because the leading $O(k)$ coefficients in both numerator and denominator are exact, the asymptotic limit $W_{\mathrm{inner}} \to 4$ as $k \gg d \gg 1$ (line 361) is completely unaffected.
- **Formal counterexample and repaired statement in Lean**:
  - `Papers.arxiv_2510_21030.innerAvgStabilizerWeight_eq7_printed_counterexample` (`Papers/arxiv_2510_21030/InnerOverlappedShor.lean`) evaluates the commuting $[[11, 1, 3]]$ CSS code `innerOverlappedShorCSS 1 3 1` at $(k, d, \ell) = (1, 3, 1)$ (satisfying all standing hypotheses $k \ge 1$, $d \ge 2$, $1 \le \ell \le \lfloor d / 2 \rfloor$), verifying total stabilizer weight $31$, stabilizer count $10$, and average weight $31 / 10$, whereas the printed subleading expressions in Eq. (7) yield numerator $27 \ne 31$, denominator $9 \ne 10$, and ratio $3 \ne 31 / 10$.
  - `Papers.arxiv_2510_21030.innerTotalStabilizerWeight_eq` and `Papers.arxiv_2510_21030.innerAvgStabilizerWeight_eq` prove the exact repaired closed form
    $$W_{\mathrm{inner}} = \frac{(2(d-\ell)(2d-1)-d)\,k + 2(d-\ell)(2d-4) + 2d}{(d^2 - 1 - d\ell)\,k + (d-1)(d-\ell) + \ell},$$
    and `Papers.arxiv_2510_21030.tendsto_innerAvgStabilizerWeight_atTop`, `Papers.arxiv_2510_21030.tendsto_innerAvgStabilizerWeight_limit_atTop`, and `Papers.arxiv_2510_21030.tendsto_innerAvgStabilizerWeight_limit_half_atTop` prove convergence to $4$.
