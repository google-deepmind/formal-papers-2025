# A SAT-Centered XAI Method for Deep Learning Based Video Understanding

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hojer Key, *A SAT-centered XAI method for Deep Learning based Video Understanding* (`arXiv:2503.23870`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `CslibFrontier.Logics.Propositional.CNF`, `CslibFrontier.Computability.Circuit.Boolean.Tseitin`, `CslibFrontier.Computability.Circuit.Boolean.CarrySave`, `Cslib.Foundations.Data.BitString`, and `Mathlib.InformationTheory.Hamming`.

## Source & Attribution

- **Title**: *A SAT-centered XAI method for Deep Learning based Video Understanding*
- **Author(s)**: Hojer Key
- **Copyright**: Copyright © 2025 Hojer Key (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.23870 (`arXiv:2503.23870v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations live in `namespace Papers.arxiv_2503_23870` and are re-exported by `Papers/arxiv_2503_23870.lean`:

- **`Papers/arxiv_2503_23870/Defs.lean`** — Core formal definitions (§4.1.1, §1.1.2, §3.3.2):
  - `ModelVar W B A F O`: disjoint partition of Boolean variables $B_W \cup B_B \cup B_A \cup B_F \cup B_O$ (`main.tex:317-321`).
  - `LogicalEncoding V F O C`, `fixFeatures`, `fixFeatureSet`, `LogicalEncoding.outputEqCNF`, `LogicalEncoding.outputNeCNF`, `LogicalEncoding.satProblem`, and `IsFaithfulEncoding` (`main.tex:321-326`, `main.tex:384-394`).
  - `flipFeatures`, `diffFeatures`, `hammingDist_flipFeatures`, `IsSufficientExplanation`, `IsMinimalAbductiveExplanation`, `IsContrastiveExplanation`, `IsMinCardContrastiveExplanation`, and `IsSubsetMinimalContrastiveExplanation` (`main.tex:48-52`, `main.tex:254-268`).
- **`Papers/arxiv_2503_23870/Encodings.lean`** — Neural discretization & CNF encodings (§3.2.1, §4.1.2, §4.1.4):
  - `neuronEval`, `reluReal`, `lipschitzWith_reluReal`, `uniformQuantize`, `abs_sub_uniformQuantize_le`, `neuronEval_discretization_error`, and `reluNeuron_discretization_error` (`main.tex:200-206`, `main.tex:394`).
  - Exact 3-clause CNF for the simplified binary threshold neuron (`thresholdNeuronEval`, `thresholdNeuronCNF`, `eval_thresholdNeuronCNF_iff`, `thresholdNeuronEncoding`, `isFaithfulEncoding_thresholdNeuron`, `main.tex:210`).
  - Full-adder and $n$-bit ripple-carry addition CNF (`fullAdderCNF`, `fullAdderCNF_arith`, `rippleAdderCNF`, `rippleAdderCNF_arith`, `rippleAdderCanonicalCNF_complete`, `main.tex:332`).
  - $n$-bit shift-and-add multiplication CNF (`bitMulCNF`, `bitMulCNF_sound`, `bitMulCNF_complete`, `main.tex:332`).
  - Sign-bit $n$-bit ReLU CNF (`reluBitCNF`, `reluCNF`, `reluCNF_toInt_eq_max`, `reluCNF_complete`, `main.tex:334`).
  - Faithful Tseitin CNF encoding for arbitrary multi-output Boolean circuits (`circuitLogicalEncoding`, `isFaithfulEncoding_circuit`), reusing `Cslib.Circuits.Boolean.tseitinCNF`.
- **`Papers/arxiv_2503_23870/WhyExplanation.lean`** — Algorithm 1 ("Why?" / abductive explanations, `main.tex:340-360`, §3.3.2, §4.1.4):
  - `EntailsOutput`, `entailsOutput_iff_not_satisfiable_neg`, and `entailsOutput_iff_isSufficientExplanation`.
  - Literal Algorithm 1 (`whyLiteralCNF`, `whyExplanationLiteral`) together with the general collapse theorem `whyExplanationLiteral_eq_empty` and concrete counterexample `whyExplanationLiteral_not_sound_on_thresholdNeuron`.
  - Repaired Algorithm 1 (`whyNegQueryCNF`, `whyExplanationRepaired`) with full proofs of soundness (`whyExplanationRepaired_entails`, `whyExplanationRepaired_sound`), subset-minimality (`whyExplanationRepaired_minimal`), completeness (`whyExplanationRepaired_complete`), exact reachability of every minimal abductive explanation (`whyExplanationRepaired_eq_of_minimal`), and threshold-neuron verification (`whyExplanationRepaired_thresholdNeuron`).
- **`Papers/arxiv_2503_23870/WhyNotExplanation.lean`** — Algorithm 2 ("Why not?" / contrastive explanations, `main.tex:362-380`, §3.3.2, §4.1.4, §1.1.2):
  - Wording clarification theorem `contrastiveHardFixed_unsat`.
  - Flip-variable CNF (`flipBitCNF`, `flipVarsCNF`, `card_true_flips_eq_hammingDist`) and pure-CNF Sinz sequential-counter cardinality constraint (`atMostKCNF`, `atMostKCNF_sound`, `atMostKCNF_complete`).
  - Bounded contrastive SAT query `contrastiveBoundedCNF` (`satisfiable_contrastiveBoundedCNF_iff`) and iterative-deepening Algorithm 2 (`whyNotMinDist`, `whyNotExplanation`) with full proofs of soundness (`whyNotExplanation_sound`), minimum-cardinality optimality (`whyNotExplanation_minCard`), subset-minimality (`whyNotExplanation_subsetMinimal`), and completeness (`whyNotExplanation_isSome_iff`, `whyNotExplanation_eq_none_iff`).
  - Complementary abductive–contrastive hitting-set duality (`abductive_inter_contrastive_nonempty`, `isSufficientExplanation_iff_hits_all_contrastive`, `exists_contrastive_subset_iff_hits_all_abductive`).
- **`Papers/arxiv_2503_23870/VideoExample.lean`** — Concrete spatio-temporal video model & joint non-vacuity witnesses (§3.2.2, §3.3.1, §4.1.2):
  - 2-frame × 2-feature recurrent video action classifier (`VideoAction`, `videoActionPredict`, `videoModelCNF`, `videoModelEncoding`, `isFaithfulEncoding_videoModel`) modeling `'jumping'` vs `'running'` (`main.tex:232`, `main.tex:241`).
  - Unconditional joint non-vacuity (`videoModel_nonvacuity`), exact abductive/contrastive evaluations (`videoModel_whyExplanation_repaired`, `videoModel_whyNotExplanation`), 3-bit multiplication witness (`bitMulCNF_threeBit_witness`), and 4-bit signed ReLU witness (`reluCNF_fourBit_witness`).

## Source-to-Lean Correspondence

| Compiled source (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2503_23870` |
| :--- | :--- |
| §1.1.2 (`main.tex:48-52`) Abductive & contrastive explanations | `IsSufficientExplanation`, `IsMinimalAbductiveExplanation`, `IsContrastiveExplanation`, `abductive_inter_contrastive_nonempty`, `isSufficientExplanation_iff_hits_all_contrastive`, `exists_contrastive_subset_iff_hits_all_abductive` |
| §3.2.1 (`main.tex:200-206`) Neuron activation & $n$-bit quantization | `neuronEval`, `uniformQuantize`, `abs_sub_uniformQuantize_le`, `neuronEval_discretization_error`, `reluNeuron_discretization_error` |
| §3.2.1 (`main.tex:210`) Binary threshold neuron CNF $(x_1 \wedge x_2) \Leftrightarrow y$ | `thresholdNeuronEval`, `thresholdNeuronCNF`, `eval_thresholdNeuronCNF_iff`, `thresholdNeuronEncoding`, `isFaithfulEncoding_thresholdNeuron` |
| §3.2.2 & §3.3.1 (`main.tex:214-248`) Spatio-temporal `'jumping'`/`'running'` video model | `VideoAction`, `videoActionPredict`, `videoModelCNF`, `videoModelEncoding`, `isFaithfulEncoding_videoModel`, `videoModel_nonvacuity` |
| §3.3.2 & §4.1.1 (`main.tex:250-269`, `314-326`) Key formal concepts ($B_W, B_B, B_A, B_F, B_O$, $E$, $Q$, $\phi \wedge Q$) | `ModelVar`, `LogicalEncoding`, `fixFeatures`, `fixFeatureSet`, `LogicalEncoding.outputEqCNF`, `LogicalEncoding.outputNeCNF`, `LogicalEncoding.satProblem`, `IsFaithfulEncoding` |
| §4.1.2 (`main.tex:332`) Full-adder, addition & shift-and-add multiplication CNF | `fullAdderCNF`, `fullAdderCNF_arith`, `rippleAdderCNF`, `rippleAdderCNF_arith`, `rippleAdderCanonicalCNF_complete`, `bitMulCNF`, `bitMulCNF_sound`, `bitMulCNF_complete`, `bitMulCNF_threeBit_witness` |
| §4.1.2 (`main.tex:334`) Sign-bit ReLU CNF encoding | `reluBitCNF`, `reluCNF`, `eval_reluCNF_iff`, `reluCNF_toInt_eq_max`, `reluCNF_complete`, `reluCNF_fourBit_witness` |
| Algorithm 1 (`main.tex:340-360`) & §4.1.4 (`main.tex:382-395`) "Why?" explanation | `whyLiteralCNF`, `whyExplanationLiteral`, `whyExplanationLiteral_eq_empty`, `whyExplanationLiteral_not_sound_on_thresholdNeuron`, `whyNegQueryCNF`, `whyExplanationRepaired`, `whyExplanationRepaired_sound`, `whyExplanationRepaired_minimal`, `whyExplanationRepaired_complete`, `whyExplanationRepaired_eq_of_minimal` |
| Algorithm 2 (`main.tex:362-380`) & §4.1.4 (`main.tex:382-395`) "Why not?" explanation | `contrastiveHardFixed_unsat`, `flipVarsCNF`, `card_true_flips_eq_hammingDist`, `atMostKCNF`, `atMostKCNF_sound`, `atMostKCNF_complete`, `contrastiveBoundedCNF`, `satisfiable_contrastiveBoundedCNF_iff`, `whyNotExplanation`, `whyNotExplanation_sound`, `whyNotExplanation_minCard`, `whyNotExplanation_subsetMinimal`, `whyNotExplanation_isSome_iff`, `whyNotExplanation_eq_none_iff` |

## Formalization Notes

1. **Algorithm 1 (`main.tex:340-360`) and §3.3.2 (`main.tex:256-260`) satisfiability vs. entailment check (`arXiv:2503.23870`)**:
   Section 1.1.2 (`main.tex:50`) and Section 2.1.1 (`main.tex:68`) define an abductive ("Why?") explanation as a minimal subset of input features that, when fixed to their values in the original video, *guarantees* (*entails*) the predicted class $c$. However, the SAT query in Section 3.3.2 (`main.tex:258`), $M \wedge F \wedge (\mathrm{output} = c)$, and Algorithm 1 (`main.tex:347-356`) test *satisfiability* of $\phi' \wedge \mathrm{fix}(F')$ with $\mathrm{output} = c$ rather than *unsatisfiability* with $\mathrm{output} \neq c$. Because dropping feature-fixing unit clauses from a satisfiable CNF formula preserves satisfiability (`Papers.arxiv_2503_23870.whyLiteralCNF_satisfiable_of_subset`), the literal deletion loop unconditionally removes every feature and returns $\emptyset$ whenever the original instance satisfies $\phi'$ (`Papers.arxiv_2503_23870.whyExplanationLiteral_eq_empty`). On the paper's own binary threshold neuron $(x_1 \wedge x_2) \Leftrightarrow y$ (`main.tex:210`) with input $(1, 1)$ predicting $y = 1$, this returns $\emptyset$, which does not guarantee $y = 1$ since $(0, 0)$ satisfies the model encoding and predicts $y = 0$ (`Papers.arxiv_2503_23870.whyExplanationLiteral_not_sound_on_thresholdNeuron`). Replacing the satisfiability test on $\mathrm{output} = c$ with the unsatisfiability test on $\mathrm{output} \neq c$ (`whyNegQueryCNF`, equivalent to logical entailment via `entailsOutput_iff_not_satisfiable_neg`) yields `Papers.arxiv_2503_23870.whyExplanationRepaired`, which satisfies full soundness, subset-minimality, and completeness (`whyExplanationRepaired_sound`, `whyExplanationRepaired_minimal`, `whyExplanationRepaired_complete`, `whyExplanationRepaired_eq_of_minimal`).

2. **Algorithm 2 (`main.tex:368-373`) modified-input variable separation (`arXiv:2503.23870`)**:
   Algorithm 2 lines 368–371 write "Encode the deep learning model and the input video into a CNF formula $\phi$" followed by $\phi''' = \phi \wedge C'$ constraining the output to an alternative class $c_2 \neq c_1$. If $\phi$ hard-fixes the model's input feature variables directly to the original video $v$, then $\phi \wedge C'$ is already unsatisfiable under any faithful encoding (`Papers.arxiv_2503_23870.contrastiveHardFixed_unsat`). Following Section 3.3.2 (`main.tex:264`), $M \wedge V' \wedge (\mathrm{output} = c_2)$, our formalization `contrastiveBoundedCNF` constrains the encoded model on modified input variables $V'$, couples $V'$ to the original values $v$ via explicit flip-indicator clauses (`flipVarsCNF`), and enforces the flip-count objective via the pure-CNF sequential counter `atMostKCNF` under iterative deepening (`whyNotExplanation`).
