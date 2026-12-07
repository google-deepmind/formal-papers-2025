# From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum Indistinguishability Obfuscation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of every compiled definition, lemma, theorem, and corollary of `arXiv:2506.19542`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2506_19542`.

## Source & Attribution

- **Title**: *From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum Indistinguishability Obfuscation*
- **Author(s)**: Tomoyuki Morimae, Yuki Shirakawa, Takashi Yamakawa
- **Copyright**: Copyright © 2025 Tomoyuki Morimae, Yuki Shirakawa, Takashi Yamakawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19542 (`arXiv:2506.19542v1`); DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.143; 53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All cited cryptographic and complexity-theoretic reductions used in the paper — including the quantum Valiant–Vazirani isolation reduction (`cor:VV`), the Boyle–Chung–Pass single-point diO extraction lemma (`lem:diO`), Goldreich's EFID-to-OWF equivalence (`lem:EFID_OWF`, via post-quantum Goldreich–Levin, Impagliazzo-style hardcore boosting, and post-quantum HILL PRGs), GGM puncturable PRFs and the Sahai–Waters PKE construction (`lem:PKE`, `cor:QCCCPKE`), fixed-randomness correctness amplification (`lem:fixed_randomness_correctness`), single-bit to multi-bit IND-CPA upgrades, and the downstream Microcrypt reductions (`QSKE → MixedOWSG ∧ EFIPair`, `QCCCSKE/QCCCPKE → EVOWPuzz ∧ OWPuzz ∧ MixedOWSG ∧ QEFIDPair ∧ EFIPair`) — are proved in full from `Mathlib`, `Cslib`, and `CslibFrontier` under standard Lean axioms.

## Main Results Mapping

All declarations below reside in `namespace Papers.arxiv_2506_19542` and are exported by `Papers/arxiv_2506_19542.lean`.

| Source Item (`arXiv:2506.19542`) | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- |
| Def. OWFs (`preliminaries.tex:51`) | `QuantumOWF` | `Primitives.lean` |
| `def:QSKE` (`preliminaries.tex:65`) | `QSKEScheme`, `QSKE` | `Primitives.lean` |
| `def:QCCC_SKE` (`preliminaries.tex:103`) | `QCCCSKEScheme`, `QCCCSKE` | `Primitives.lean` |
| `def:QCCC_PKE` (`preliminaries.tex:107`) | `QCCCPKEScheme`, `QCCCPKE` | `Primitives.lean` |
| Def. `i.o.BQP` (`preliminaries.tex:149`) | `ioBQP` | `Complexity.lean` |
| Def. `UP` (`preliminaries.tex:159`) | `PromiseUP` | `Complexity.lean` |
| `cor:VV` (`preliminaries.tex:170`) | `cor_VV` | `Complexity.lean` |
| `def:qiO` (`def_obf.tex:3`) | `QuantumEncObf`, `QuantumEncObf.IsIO` | `Obfuscation.lean` |
| `def:variant_qiO` (`def_obf.tex:44`) | `ObfScheme`, `ClassicalEncObf`, `ObfScheme.IsIO` | `Obfuscation.lean` |
| `def:diO` (`def_obf.tex:61`) | `ObfScheme.IsSinglePointDiO`, `ClassicalEncObf.IsSinglePointDiOSecure`, `QuantumEncObf.IsSinglePointDiOSecure` | `Obfuscation.lean` |
| `lem:diO` (`def_obf.tex:92`) | `lem_diO` | `DiO.lean` |
| `thm:main` (`main_theorem.tex:23`) | `thm_main`, `thm_main_classical`, `thm_main_quantum` | `MainTheorem.lean` |
| `thm:QQQ_QSKE` (`implication.tex:6`) | `thm_QQQ_QSKE` | `ImplicationsQSKE.lean` |
| `cor:QQQ_OWSG_EFI` (`implication.tex:88`) | `cor_QQQ_OWSG_EFI` | `ImplicationsQSKE.lean` |
| `thm:QQC_QCCC_SKE` (`implication.tex:104`) | `thm_QQC_QCCC_SKE` | `ImplicationsQCCCSKE.lean` |
| `cor:QQC_EVOWPuzz` (`implication.tex:117`) | `cor_QQC_EVOWPuzz` | `ImplicationsQCCCSKE.lean` |
| `thm:QCC_QCCC_PKE` (`implication.tex:124`) | `thm_QCC_QCCC_PKE` | `ImplicationsPKE.lean` |
| `lem:fixed_randomness_correctness` (`implication.tex:128`) | `lem_fixed_randomness_correctness` | `FixedRandIO.lean` |
| `cor:QCC_EVOWPuzz` (`implication.tex:208`) | `cor_QCC_EVOWPuzz` | `ImplicationsPKE.lean` |
| `thm:CQC_OWF_QCCC_PKE` (`implication.tex:217`) | `thm_CQC_OWF_QCCC_PKE` | `SahaiWatersPKE.lean` |
| `lem:EFID_OWF` (`implication.tex:221`) | `lem_EFID_OWF` | `PostQuantumHILL.lean` |
| `lem:PKE` (`implication.tex:229`) | `lem_PKE` | `SahaiWatersPKE.lean` |
| `cor:QCCCPKE` (`implication.tex:234`) | `cor_QCCCPKE` | `SahaiWatersPKE.lean` |
| `thm:CCC_OWF_PKE` (`implication.tex:284`) | `thm_CCC_OWF_PKE` | `SahaiWatersPKE.lean` |

## Module Overview

- **Quantum computation & circuit foundations**: `QPT.lean`, `QPTComposition.lean`, `QPTBlocks.lean`, `QPTCombinators.lean`, `QPTAdvice.lean`, `QPTFeed.lean`, `ClassicalQPTLoop.lean`, `Circuits.lean`, `CircuitGadgets.lean`, `Primitives.lean`.
- **Complexity & obfuscation**: `Complexity.lean`, `Obfuscation.lean`, `ObfFeed.lean`, `ObfHybrid.lean`, `NonUniformHybrid.lean`, `DiOExtractor.lean`, `DiOMultiCopy.lean`, `DiO.lean`.
- **Core worst-case-to-average-case reduction (`thm:main`)**: `MainTheoremBase.lean`, `MainTheorem.lean`.
- **Microcrypt & encryption reductions**: `PrimitiveReductions.lean`, `PrimitiveReductionsQuantum.lean`, `EncryptionReductions.lean`, `EncryptionMultiBit.lean`, `EncryptionConsequences.lean`, `QCCCToOWSG.lean`, `QSKEToOWSG{Helpers,Bundle,Finish,}.lean`, `QSKEToEFI{Helpers,POVM,Samplers,}.lean`, `PKEUpgrade.lean`.
- **Post-quantum OWF/EFID/PRG/Puncturable-PRF toolkit**: `EFIDAmplify.lean`, `EFIDToOWFHelpers.lean`, `EFIDToOWF.lean`, `WeakOWFToOWF.lean`, `PostQuantumGL{Base,}.lean`, `PostQuantumBoosting{Base,Analytic,Learner,Prog,Train,}.lean`, `PostQuantumHILL{Base,}.lean`, `PuncturablePRF.lean`.
- **Section 5 implications across all five quantum iO regimes**: `ImplicationsHelpers.lean`, `ImplicationsQSKE{Helpers,Bank,Sim,}.lean`, `ImplicationsQCCCSKE{Sim,}.lean`, `FixedRandIO.lean`, `ImplicationsPKE.lean`, `SahaiWatersPKE.lean`.
- **Non-vacuity & formalization-notes witnesses**: `Witnesses.lean`.

## Formalization Notes

1. **Key argument in the IND-CPA game of `def:QCCC_PKE` (`preliminaries.tex:133`, `arXiv:2506.19542`)**: Step 3 of the IND-CPA security definition for QCCC PKE in `preliminaries.tex:133` writes $\mathrm{ct}_b \gets \mathrm{Enc}(\mathrm{sk}, \mathrm{msg}_b)$ rather than $\mathrm{Enc}(\mathrm{pk}, \mathrm{msg}_b)$, whereas lines 114 and 124 specify the encryption syntax as $\mathrm{Enc}(\mathrm{pk}, \mathrm{msg}) \to \mathrm{ct}$. Because the literal `sk` substitution would allow a 100%-correct plaintext-in-the-clear scheme to achieve zero distinguishing advantage (witnessed under standard Lean axioms by `Papers.arxiv_2506_19542.swapCounterexamplePKE_isCorrect`, `Papers.arxiv_2506_19542.swapCounterexamplePKE_literal_sk_indCpa`, and `Papers.arxiv_2506_19542.swapCounterexamplePKE_not_indCpa` in `Witnesses.lean`), `QCCCPKEScheme.indCpaGame` formalizes the intended public-key encryption call $\mathrm{Enc}(\mathrm{pk}, \mathrm{msg}_b)$, matching both the syntax of `def:QCCC_PKE` and the proofs of `thm:QCC_QCCC_PKE` and `cor:QCCCPKE`.
2. **Circuit-size padding in `lem:diO` (`def_obf.tex:92-94`, `arXiv:2506.19542`)**: Because `def:qiO` (`def_obf.tex:25`) restricts indistinguishability to functionally equivalent circuits of the exact same size, the Boyle–Chung–Pass hybrid circuits $C_{b,t}$ used in the single-point diO extraction proof have strictly larger size $2|C| + 4n + 8 > |C|$ (witnessed by `Papers.arxiv_2506_19542.boolCircuit_padDiO_size_gt` in `Witnesses.lean`). Accordingly, `Papers.arxiv_2506_19542.lem_diO` establishes single-point diO extractability for the standard padded obfuscator `O.pad` (`O.IsIO → O.pad.IsSinglePointDiO`), which preserves `(X, Y, Z)`-iO (`ObfScheme.isIO_pad`). Every downstream headline theorem (`thm_main`, `thm_QQQ_QSKE`, `thm_QQC_QCCC_SKE`, `thm_QCC_QCCC_PKE`, `thm_CQC_OWF_QCCC_PKE`, `thm_CCC_OWF_PKE`, and all corollaries) takes the unpadded hypothesis `O.IsIO` directly.
