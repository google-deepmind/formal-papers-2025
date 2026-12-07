# Getting Almost All the Bits from a Quantum Random Access Code

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Han-Hsuan Lin and Ronald de Wolf, *Getting almost all the bits from a
quantum random access code* (`arXiv:2506.01903`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Getting almost all the bits from a quantum random access code*
- **Author(s)**: Han-Hsuan Lin, Ronald de Wolf
- **Copyright**: Copyright © 2025 Han-Hsuan Lin, Ronald de Wolf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.01903 (`arXiv:2506.01903v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A quantum random access code (QRAC) encodes an `n`-bit string `x ∈ {0, 1}^n` into an `m`-qubit
density matrix `ρ_x` so that any single requested bit `x_i` can be recovered with probability at
least `p` (with standing assumption `p > 1 / 2`, formalized at the sharp boundary `1 / 2 ≤ p`).
This package formalizes all definitions, facts, remarks, equations, protocol constructions,
theorems, concrete 2-to-1 QRAC calculations, and open-conjecture statements from `arXiv:2506.01903`:

1. **Pretty Good Measurement (PGM) & Average-Case Decoding (`PGM.lean`)**: proves the two-state
   PGM lower bound `p_PGM ≥ p_max^2 + (1 - p_max)^2` (Eq. (1)), Nayak's full-identification bound
   `≤ 2^(m - n)` (Footnote 2), and **Theorem 2**: for any prior `P_X`, measuring `ρ_x` with the
   PGM yields `E_{x ~ P_X, y ~ Tr(Q_y ρ_x)} [d_H(x, y)] ≤ 2 p (1 - p) n`.
2. **Worst-Case Decoding via Minimax (`WorstCase.lean`)**: proves **Theorem 3** using Sion's
   minimax theorem (`Sion.exists_isSaddlePointOn`), obtaining a single input-independent POVM with
   worst-case expected Hamming distance `≤ 2 p (1 - p) n` for every `x ∈ {0, 1}^n`, together with
   structural properties of **Conjecture 1** (`QRACWorstCaseBitConjecture`).
3. **Qubit Lower Bound (`LowerBound.lean`)**: proves **Theorem 4** via Holevo's bound
   (`Cslib.Quantum.mutualInfo_measureDensity_qubits_le`) and Theorem 2:
   `m ≥ (1 - H(2 p (1 - p))) n - log₂(n + 1)`.
4. **Max-Information & Channel Compression (`MaxInfo.lean`, `Compression.lean`)**: proves
   **Fact 1**, attainment of `I_max`, **Fact 2** (data processing under CPTP maps and the
   `I_max ≤ log₂ d` dimension bound, giving `C_max ≤ m` for POVM measurements of `m`-qubit states),
   **Remark 1** (support invariance of `I_max` and uniform attainment of `C_max`), and
   **Theorem 1** (one-way rejection-sampling channel compression with worst-case message length
   `≤ C_max(E) + max 0 (log₂(ln(1 / η))) + 1`, and `≤ C_max(E) + log₂(log₂(1 / η)) + 1` for
   `0 < η ≤ 1 / 2`).
5. **Converting QRACs to Classical RACs (`QRACtoRAC.lean`)**: formalizes **Protocol 1** (XOR pad +
   cyclic shift symmetrization), proves **Eq. (3)** (per-bit accuracy `≥ 1 - 2 p (1 - p)`), and
   proves **Theorem 5** (converting any `(n, m, p)`-QRAC into a classical
   `(n, m', 1 - 2 p (1 - p) - η)`-RAC with `m' ≤ m + log₂ n + 3 log₂(1 / η) + 7` and hence
   `m' ≤ m + O(log n + log(1 / η))`, embedding as a diagonal QRAC via `ClassicalRAC.toQRAC`).
6. **Concrete 2-to-1 QRAC & Tightness (`Examples.lean`)**: constructs the standard
   `(2, 1, cos²(π/8))`-QRAC (Figure 1), proves its exact uniform PGM `Q_y = (1 / 2) • ρ_y`,
   `p_PGM = p_max = 1 / 2`, per-bit accuracy `3 / 4 = 1 - 2 p (1 - p)`, and expected Hamming
   distance `1 / 2 = 2 p (1 - p) * 2`, witnessing tightness of Theorems 2 and 3 alongside
   non-degenerate witnesses for all core structures.

## Module Overview

- `Papers/arxiv_2506_01903.lean`: top-level re-export umbrella.
- `Papers/arxiv_2506_01903/Defs.lean`: core definitions (`QRAC`, `ClassicalRAC`,
  `ClassicalRAC.toQRAC`, `binaryEntropyBits`, `ensembleAvg`, `invSqrtPosSemidef`, `suppProj`,
  `ensembleSuccessProb`, `maxSuccessProb`, `expectedHammingDistAt`, `expectedHammingDist`,
  `QRACWorstCaseBitConjecture`, `cqState`, `vonNeumannEntropy`, `condVonNeumannEntropy`,
  `quantumMutualInfo`, `condQuantumMutualInfo`, `maxRelEntropyReal`, `maxRelEntropy`, `maxInfo`,
  `CPTPMap`, `ClassicalChannel`, `shannonCapacity`, `maxChannelCapacity`, `OneWayProtocol`).
- `Papers/arxiv_2506_01903/PGM.lean`: `pgmPOVM`, Eq. (1), Footnote 2, and Theorem 2.
- `Papers/arxiv_2506_01903/WorstCase.lean`: Theorem 3 and Conjecture 1 consequences.
- `Papers/arxiv_2506_01903/LowerBound.lean`: Theorem 4.
- `Papers/arxiv_2506_01903/MaxInfo.lean`: Fact 1, `maxInfo` attainment, Fact 2, POVM CPTP
  channel bound `C_max ≤ m`, and Remark 1.
- `Papers/arxiv_2506_01903/Compression.lean`: Theorem 1 (rejection-sampling channel compression).
- `Papers/arxiv_2506_01903/QRACtoRAC.lean`: Protocol 1, Eq. (3), and Theorem 5 (QRAC-to-RAC
  conversion via Theorem 1 + Newman's trick).
- `Papers/arxiv_2506_01903/Examples.lean`: standard 2-to-1 QRAC (Figure 1), exact PGM tightness,
  and non-vacuity witnesses.

## Theorem & Definition Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2506_01903.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:143-148`) | `QRAC`, `ClassicalRAC`, `ClassicalRAC.toQRAC` | `Defs.lean` |
| Standard 2-to-1 QRAC & Fig. 1 (`main.tex:150-173`, `263-267`) | `twoToOneQRAC`, `twoToOneQRAC_uniform_avg`, `twoToOneQRAC_pgm_effect`, `twoToOneQRAC_pgm_successProb`, `twoToOneQRAC_maxSuccessProb`, `twoToOneQRAC_pgm_bit_accuracy`, `twoToOneQRAC_pgm_expectedHammingDistAt` | `Examples.lean` |
| Footnote 2 (`main.tex:196`) | `nayak_sum_identification_le`, `nayak_full_identification_bound` | `PGM.lean` |
| Section 2.1 PGM & Eq. (1) (`main.tex:232-261`) | `pgmPOVM`, `two_state_pgm_success_ge_of_povm`, `two_state_pgm_success_ge_max` | `PGM.lean` |
| Definition 2 (`\label{def:entropy}`, `main.tex:277-282`) | `vonNeumannEntropy` (`Cslib.Quantum.vonNeumannEntropy`) | `Defs.lean` |
| Definition 3 (`\label{def:cond-entropy}`, `main.tex:286-292`) | `condVonNeumannEntropy` | `Defs.lean` |
| Definition 4 (`\label{def:mutinfo}`, `main.tex:301-311`) | `quantumMutualInfo`, `condQuantumMutualInfo` | `Defs.lean` |
| Definition 5 (`main.tex:324-328`) | `maxRelEntropyReal`, `maxRelEntropy` | `Defs.lean` |
| Definition 6 (`\label{def:maxinfo}`, `main.tex:331-338`) | `maxInfo`, `exists_densityMatrix_maxInfo_eq`, `maxInfo_eq_sInf_maxRelEntropyReal` | `Defs.lean`, `MaxInfo.lean` |
| Fact 1 (`\label{rhoablessthanrhoaidentity}`, `main.tex:343-363`) | `cqState_le_one_kronecker_right`, `cqState_le_left_kronecker_one` | `MaxInfo.lean` |
| Fact 2 (`\label{fact:mono}`, `main.tex:365-375`) | `maxInfo_cptp_le`, `maxInfo_cqState_le_logb_card`, `povmMeasurementCPTP`, `maxChannelCapacity_povm_qubits_le` | `MaxInfo.lean` |
| Definition 7 (`\label{def:max_capcity}`, `main.tex:424-439`) | `ClassicalChannel`, `shannonCapacity`, `maxChannelCapacity` | `Defs.lean` |
| Remark 1 (`\label{rmk:cmax}`, `main.tex:441-443`) | `maxInfo_channelCQState_eq_of_support_eq`, `maxChannelCapacity_eq_uniform`, `exists_refDist_maxChannelCapacity` | `MaxInfo.lean` |
| Definition 8 (`\label{def:one-way}`, `main.tex:451-460`) | `OneWayProtocol`, `OneWayProtocol.output`, `OneWayProtocol.worstCaseMsgLen`, `OneWayProtocol.maxWorstCaseMsgLen` | `Defs.lean` |
| Theorem 1 (`\label{thm:max_capacity}`, `main.tex:471-499`) | `channel_message_compression`, `channel_message_compression_loglog` | `Compression.lean` |
| Theorem 2 (`\label{th:QRACmostbitsavcase}`, `main.tex:518-546`) | `qrac_pgm_bit_error_le`, `qrac_pgm_expected_hamming_dist_le` | `PGM.lean` |
| Theorem 3 (`\label{th:QRACmostbitsworstcase}`, `main.tex:580-587`) | `qrac_worst_case_expected_hamming_dist_le` | `WorstCase.lean` |
| Theorem 4 (`\label{th:lowerboundonm}`, `main.tex:596-598`) | `qrac_qubit_lower_bound` | `LowerBound.lean` |
| Protocol 1 & Eq. (3) (`\label{prot:sym}`, `main.tex:696-718`) | `symmetrizedOutput`, `symmetrized_protocol_bit_error_le`, `symmetrized_protocol_bit_accuracy` | `QRACtoRAC.lean` |
| Theorem 5 (`\label{th:QRACtoRAC}`, `main.tex:667-764`) | `qrac_to_classicalRAC_explicit`, `qrac_to_classicalRAC` | `QRACtoRAC.lean` |
| Conjecture 1 (`\label{con:QRACworst_y_open}`, `main.tex:795-802`) | `QRACWorstCaseBitConjecture`, `qracWorstCaseBitConjecture_implies_worst_case`, `qracWorstCaseBitConjecture_one` | `Defs.lean`, `WorstCase.lean` |

## Upstream Libraries Reused

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier` carriers and
theorems, including:

- Quantum density matrices, pure states, partial traces, POVMs, Holevo's bound, and support order:
  `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`,
  `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.POVM`, `Cslib.Quantum.POVM.densityProb`,
  `Cslib.Quantum.POVM.measureDensity`, `Cslib.Quantum.POVM.map`,
  `Cslib.Quantum.vonNeumannEntropy`, `Cslib.Quantum.mutualInfo_measureDensity_qubits_le`,
  `Cslib.Quantum.SupportLE`.
- Information theory, probability, concentration, and statistical distance:
  `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.dist`,
  `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.conditionalEntropy`,
  `Cslib.Probability.PMF.mutualInfo`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.coin`,
  `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`.
- Analysis, minimax, binary entropy, and Hamming distance:
  `Sion.exists_isSaddlePointOn`, `Real.binEntropy`, `hammingDist`, and Hermitian functional
  calculus (`cfc`).
