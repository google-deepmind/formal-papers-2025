# Private LoRA Fine-tuning of Open-Source LLMs with Homomorphic Encryption

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, homomorphic encryption protocol algebra, quantization identities, communication/computation sizing formulas, and honest-but-curious security reductions from `arXiv:2505.07329`.

## Source & Attribution

- **Title**: *Private LoRA Fine-tuning of Open-Source LLMs with Homomorphic Encryption*
- **Author(s)**: Jordan Frery, Roman Bredehoft, Jakub Klemsa, Arthur Meyre, Andrei Stoian
- **Copyright**: Copyright © 2025 Jordan Frery, Roman Bredehoft, Jakub Klemsa, Arthur Meyre, Andrei Stoian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07329 (`arXiv:2505.07329v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic identities, protocol correctness theorems, noise-growth and rounding bounds, communication expansion and FLOP sizing derivations, and honest-but-curious security reductions in Sections 2–5 and the exact arithmetic checks in Section 6.3 of `main.tex` (`arXiv:2505.07329`). All theorems are proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2505_07329`. Empirical benchmarks on Llama-3.2-1B (loss curves, validation perplexity, GPU latency measurements, bit-error heatmaps, and qualitative text generations in Section 6) are experimental evaluations and are outside theorem formalization.

## Modules & Source Correspondence

| Module | Paper Section (`main.tex`) | Main Definitions & Theorems |
| :--- | :--- | :--- |
| `Papers.arxiv_2505_07329.RLWE` | §3 (`main.tex:105-145`) | `RLWECiphertext`, `LWECiphertext`, `negacyclicX`, `sampleExtract`, `sampleExtract_phase`, `keySwitch`, `keySwitch_phase`, `keySwitch_phase_powTwo`, `keySwitch_noise_bound_powTwo`, `RLWECiphertext.rotate`, `RLWECiphertext.modulusSwitch`, `modulusSwitch_phase_error`, `decode_exact_of_noise_lt`, `msb_recovery_of_lsb_noise_lt` |
| `Papers.arxiv_2505_07329.Quantization` | §4.2 (`main.tex:167-221`, Eq. `eq:uniformq`) | `affineScale`, `affineZeroPoint`, `affineQuantize`, `affineDequantize`, `symQuantize`, `symDequantize`, `affineQuantize_dequantize_error`, `affineQuantize_mem_range`, `affineZeroPoint_symmetric_unsigned`, `affine_dotProduct_expansion`, `symmetric_dotProduct_eq`, `symQuantize_dotProduct_error` |
| `Papers.arxiv_2505_07329.EncVecMatMul` | §4.3 & §4.5 (`main.tex:222-247, 280-302`, Eqs. `eq:LWEdot`, `eq:pack_rotate`, `eq:gpu_keyswitch`) | `numBlocks`, `encodeInputBlock`, `encodeWeightBlockRev`, `coeff_last_mul_eq_sum`, `sum_coeff_last_blocks_eq_dotProduct`, `encDotProduct`, `encDotProduct_phase`, `encDotProduct_noise_bound`, `packRotate`, `encVecMatMul`, `packRotate_phase`, `encVecMatMul_preModSwitch_phase`, `packRotateBlock`, `packRotateBlock_phase`, `packRotate_wraparound_collision_counterexample`, `gpuKeySwitchRow`, `gpuKeySwitch_eq_keySwitch` |
| `Papers.arxiv_2505_07329.LoRAAndSizing` | §2.1, §4.1, §4.4, §4.6, §6.3 (Eqs. `eq:lora`, `eq:client_comp`, Table 1) | `loraLinear`, `splitLoraLinear`, `splitLoraLinear_eq_loraLinear`, `loraParamCount_lt_full`, `loraParamCount_llama_lt_one_percent`, `splitLora_endToEnd_quantized_correct`, `outputExpansionFactor_eq`, `table1_input_expansion`, `table1_output_expansion`, `server_to_client_transfer_discrepancy`, `signed8Bit_dotProduct_bound`, `table1_overflow_margins`, `attnLoraFlops_eq`, `ffnLoraFlops_eq`, `forwardLayerFlops_eq`, `llama1B_client_flops_values`, `clientFlops_eq9_factor_discrepancy` |
| `Papers.arxiv_2505_07329.Security` | §5 (`main.tex:326-352`) | `InteractiveHEProtocol`, `InteractiveHEProtocol.EvalCorrect`, `eval_realExecution_eq_cleartext`, `eval_realExecution_finalState`, `eval_realServerView_eq`, `idealServerView`, `hopAdversary`, `semiHonest_server_privacy_concrete`, `semiHonest_two_runs_indistinguishable`, `semiHonest_server_privacy_negligible`, `rlweMultiEncrypt_advantage_uniform_eq`, `rlweMultiEncrypt_two_msgs_advantage_le`, `pkRLWE_two_msgs_advantage_le`, `protocol_nonvacuity_witness` |
| `Papers.arxiv_2505_07329` | Umbrella re-export | Re-exports all five modules above. |

### Upstream Reuse

The formalization directly reuses canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers rather than reimplementing them:

- `Cslib.Negacyclic`, `Cslib.rotMatrix`, `Cslib.negacyclicMul`, and `Cslib.sum_abs_rotMatrix_apply` (`CslibFrontier.Foundations.Algebra.Negacyclic`) for $R_q = \mathbb{Z}_q[X]/(X^N + 1)$, `SampleExtract`, and modulus-switching noise bounds.
- `ZMod.modulusSwitch` and `ZMod.modulusSwitch_intCast` (`CslibFrontier.Foundations.Data.ZMod.ModulusSwitch`) for `ModulusSwitch` and nearest-integer plaintext decoding.
- `Cslib.Crypto.LWE.Trapdoor.scalarDecomp` and `gadgetVector` (`CslibFrontier.Crypto.Computational.LWE.Trapdoor.Gadget`) for binary gadget decomposition in `KeySwitching`.
- `Cslib.Crypto.PKE`, `Cslib.Crypto.PKE.cpaExperiment`, `Cslib.Crypto.TwoStage`, `Cslib.Crypto.Game`, `Cslib.Crypto.Game.advantage_hybrid_le`, `Cslib.Crypto.Negligible`, `Cslib.ProbComp`, `Cslib.ProbComp.eval_mapM_splice`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.piFin`, and `Cslib.Crypto.advantage_realEncryptionView_msg_le` for the interactive protocol, hybrid IND-CPA reduction, and RLWE semantic security theorems.

## Formalization Notes

Three minor statement and arithmetic discrepancies in `main.tex` (`arXiv:2505.07329`) are clarified and accompanied by compiling standard-Lean-axioms witnesses:

1. **Output block partitioning in Eq. `eq:pack_rotate` (`main.tex:241-244`)**: Eq. `eq:pack_rotate` sums rotated key-switched ciphertexts over `j = 0, …, d_out - 1` into a single degree-`N` RLWE ciphertext. This packs all `d_out` outputs without slot interference when `d_out ≤ N` (`Papers.arxiv_2505_07329.packRotate_phase`, `encVecMatMul_preModSwitch_phase`). When `d_out > N` (as in Table 2 with `N = 2048` and `d_out ∈ {3072, 8192}`), negacyclic rotation satisfies $X^N = -1$ (`negacyclicX_pow_self`), causing slot `j = N` to wrap around and subtract from slot `0` (`Papers.arxiv_2505_07329.packRotate_wraparound_collision_counterexample`). The general multi-block packing matching `L' = ⌈d_out / N⌉` (`main.tex:510`) is formalized in `packRotateBlock` and proved exact for arbitrary `d_out` in `Papers.arxiv_2505_07329.packRotateBlock_phase`.
2. **Forward + backward factor in Eq. `eq:client_comp` (`main.tex:319-323`, `main.tex:499-501`)**: Section 4.6 (`main.tex:319`) states that the backward pass costs roughly `2×` the forward pass (so forward + backward is `3×` forward), and Section 6.3 (`main.tex:500-501`) evaluates `3 × 16 = 48` times the per-layer forward count `1,802,240` to obtain `86,507,520 ≈ 86.5 × 10^6` FLOPs (`Papers.arxiv_2505_07329.llama1B_client_flops_values`). However, Eq. `eq:client_comp` (`main.tex:322`) and `main.tex:499` print a leading factor `2 × n_layers` instead of `3 × n_layers`, which yields `32 × 1,802,240 = 57,671,680 ≠ 86,507,520` (`Papers.arxiv_2505_07329.clientFlops_eq9_factor_discrepancy`).
3. **Server-to-client transfer per layer in Section 6.3 (`main.tex:513` vs. Section 4.4 `main.tex:277`)**: Section 4.4 (`main.tex:277`) computes the full two-component output RLWE ciphertext `(A', B')` at Table 1 parameters (`N = 2048, q_out = 26`) as `2 × 6656 = 13,312` bytes (`Papers.arxiv_2505_07329.table1_output_expansion`). For 16 tokens (`1` block/token), this gives `16 × 13,312 = 212,992` bytes (`≈ 213` kB), whereas Section 6.3 (`main.tex:513`) multiplies by the single-component size `6656` bytes (`16 × 6656 = 106,496 ≈ 107` kB; `Papers.arxiv_2505_07329.server_to_client_transfer_discrepancy`).
