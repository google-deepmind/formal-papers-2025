# Steganography Beyond Space-Time with Chain of Multimodal AI (`arXiv:2502.18547`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and equations (Eqs. (1)–(15) and Preliminaries capacity) in Ching-Chun Chang and Isao Echizen, *"Steganography Beyond Space-Time with Chain of Multimodal AI"* (`arXiv:2502.18547`, DOI `10.1038/s41598-025-97238-2`), proved entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *Steganography Beyond Space-Time with Chain of Multimodal AI*
- **Author(s)**: Ching-Chun Chang, Isao Echizen
- **Copyright**: Copyright © 2025 Ching-Chun Chang, Isao Echizen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18547 (`arXiv:2502.18547v2`); DOI: https://doi.org/10.1038/s41598-025-97238-2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper (`main.tex`) is a methodology and empirical evaluation study without numbered `\begin{theorem}` environments: it introduces a six-stage multimodal AI steganography pipeline (Eqs. (1)–(3), (7)–(11)), a keyword-biased softmax language-model sampler (Eqs. (4)–(6)), and a binomial survival-function hypothesis-testing decoder for zero-bit and multi-bit capacity (Eqs. (12)–(15)), followed by empirical evaluations using Whisper, Llama 3.2, XTTS, Wav2Lip, FaceNet, SpeechBrain, BERT, SimSwap, HiDDeN, and WavMark.

This formalization faithfully models all 15 equations of the Methodology and the Preliminaries capacity definition on canonical `Mathlib`, `Cslib`, and `CslibFrontier` probability carriers, and proves their exact mathematical properties under standard Lean axioms. Empirical neural-network experiments and plots in the Evaluations section (`main.tex:273-349`) are outside deductive formalization.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_18547/Defs.lean` | Core definitions for Preliminaries capacity (`log₂ \|S\|`), Eqs. (4)–(6) biased softmax (`PMF V`), Eqs. (12)–(15) binomial survival decoding, and Eqs. (1)–(3), (7)–(11) `MultimodalPipeline`. |
| `Papers/arxiv_2502_18547/BiasedSoftmax.lean` | Exact exponential-tilting keyword mass formula, `e^α` odds-ratio amplification, strict per-token amplification/suppression, monotonicity and saturation `P_α(W) → 1`, within-set conditional ratio invariance (`main.tex:185`), exact KL divergence (`≤ α`), exact total-variation distance, and Pinsker secrecy bound (`main.tex:126`). |
| `Papers/arxiv_2502_18547/BinomialDecoding.lean` | Measure-theoretic agreement of Eq. (13) with `ProbabilityTheory.binomial` and `ProbabilityTheory.cdf`, strict antitonicity on `{0, ..., n}`, exact two-sided zero-bit false-alarm bounds for Eq. (14) versus inclusive upper-tail Type-I control, multi-bit argmin–argmax equivalence for Eq. (15), exact Poisson–Binomial / Binomial laws for Eq. (12), stochastic dominance (TPR ≥ FPR), and Hoeffding concentration bounds on zero-bit and `b`-bit (`\|K\| = 2^b`) multi-bit collision error (`main.tex:301`). |
| `Papers/arxiv_2502_18547/Pipeline.lean` | Linguistic-domain orthogonality and invariance under visual and transcript-preserving hybrid audiovisual manipulations (`main.tex:130`), end-to-end encode-attack-decode recovery, and unconditional non-degenerate concrete witnesses using the paper's default parameters (`δ = 1/2`, `α = 4`, `θ = 3/100`). |
| `Papers/arxiv_2502_18547.lean` | Root re-export umbrella for `Papers.arxiv_2502_18547`. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_18547` |
| :--- | :--- |
| Preliminaries, Capacity (`main.tex:118, 146, 301`) | `symbolCapacity`, `symbolCapacity_eq_of_card_eq`, `symbolCapacity_of_card_eq_two_pow` |
| Eqs. (1)–(3), (7)–(11) (`main.tex:150-232`) | `MultimodalPipeline`, `encodeContainer`, `decodeTranscript`, `decodeTranscript_encodeContainer` |
| Eq. (4) (`main.tex:172`) | `keywordRatio`, `keywordRatio_pos_iff`, `keywordRatio_lt_one_iff`, `keywordMass_const_zero` |
| Eqs. (5)–(6) (`main.tex:175-185`) | `biasedLogit`, `biasedSoftmax`, `biasedSoftmaxPMF`, `keywordMass_eq`, `keywordMass_odds_eq`, `biasedSoftmax_gt_unbiased_of_mem`, `biasedSoftmax_lt_unbiased_of_notMem`, `keywordMass_strictMono_bias`, `tendsto_keywordMass_atTop`, `biasedSoftmax_div_of_mem`, `biasedSoftmax_div_of_notMem` |
| Secrecy analysis (`main.tex:126, 316-318`) | `toReal_klDiv_biasedSoftmaxPMF`, `toReal_klDiv_biasedSoftmaxPMF_le`, `dist_biasedSoftmaxPMF_eq`, `dist_biasedSoftmaxPMF_closed_form`, `dist_biasedSoftmaxPMF_le_sqrt_half_bias` |
| Eq. (12) (`main.tex:246`) | `keywordCount`, `listKeywordCount`, `map_keywordCount_tokenSeqPMF`, `toMeasure_map_keywordCount_stationary` |
| Eq. (13) (`main.tex:250`) | `binomialCDF`, `binomialSF`, `binomialCDF_eq_measureReal_Iic`, `binomialCDF_eq_cdf_map_cast`, `binomialSF_eq_measureReal_Ioi`, `binomialSF_antitone`, `binomialSF_strictAntiOn` |
| Eq. (14) (`main.tex:253-257`) | `ZeroBitDetected`, `isUpperSet_zeroBitDetected`, `zeroBitFalseAlarm_exact_bounds`, `inclusiveUpperTail_falseAlarm_le`, `tokenSeqPMF_count_stochasticallyDominates`, `zeroBit_detectionProb_ge_unbiased`, `tokenSeqPMF_count_le_mean_sub_le`, `tokenSeqPMF_count_ge_mean_add_le` |
| Eq. (15) (`main.tex:260, 301`) | `IsMultiBitDecision`, `IsMaxKeywordKey`, `isMultiBitDecision_iff_isMaxKeywordKey`, `exists_isMultiBitDecision`, `multiBit_error_prob_le`, `multiBit_error_prob_le_two_pow` |
| Orthogonality / Robustness (`main.tex:130, 331`) | `zeroBitContainerDetected_of_audio_eq`, `zeroBitContainerDetected_of_transcript_eq`, `isMultiBitContainerDecision_of_transcript_eq`, `zeroBitContainerDetected_encodeContainer_attack`, `isMultiBitContainerDecision_encodeContainer_attack`, `concrete_pipeline_hybrid_attack_witness` |

## Formalization Notes

- **Token notation in Eq. (12) (`main.tex:246`, `arXiv:2502.18547`):** Eq. (12) writes `t = ∑_{w=1}^n 𝟙(z_w ∈ W)`, reusing the symbol `z_w` that denotes the logit of token `w` in Eq. (5) (`main.tex:175`). In the formalization, the logit function `z : V → ℝ` and the query token sequence `tokens : Fin n → V` are kept distinct (`biasedLogit` vs. `keywordCount`).
- **Discrete false-alarm rate of the strict survival function in Eqs. (13)–(14) (`main.tex:250-257`, `arXiv:2502.18547`):** Eq. (13) defines `SF(t) = 1 - ∑_{i=0}^t C(n, i) δ^i (1 - δ)^{n - i} = ℙ_{T ~ Bin(n, δ)}(T > t)`, and Eq. (14) detects a message when `SF(t) < θ`. Because `Bin(n, δ)` is discrete, `SF(n) = 0 < θ` for every `θ > 0`, and for any `0 < θ ≤ SF(0)` the minimal accepting count `t₀ ∈ {1, ..., n}` has exact null false-alarm rate `ℙ(SF(T) < θ) = ℙ(T ≥ t₀) = SF(t₀ - 1) ∈ [θ, θ + Bin(n, δ).real {t₀})` (`Papers.arxiv_2502_18547.zeroBitFalseAlarm_exact_bounds`). For small `n`, this boundary point mass is non-negligible: at `n = 2`, `δ = 1/2`, and `θ = 3/100`, `Papers.arxiv_2502_18547.zeroBitFalseAlarm_witness_two` proves `SF(2) = 0 < 3/100`, `SF(1) = 1/4 ≥ 3/100`, and exact false-alarm rate `1/4 > 3/100`. By contrast, thresholding the inclusive upper-tail p-value `inclusiveUpperTail n δ t = ℙ(T ≥ t) ≤ θ` guarantees null false-alarm rate `≤ θ` for all `n`, `δ`, and `θ ≥ 0` (`Papers.arxiv_2502_18547.inclusiveUpperTail_falseAlarm_le`).
