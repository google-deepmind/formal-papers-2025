# Formalization of `arXiv:2511.06336`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Enhancing Deep Learning-Based Rotational-XOR Attacks on Lightweight Block Ciphers Simon32/64 and Simeck32/64*
- **Author(s)**: Chengcai Liu, Siwei Chen, Zejun Xiang, Shasha Zhang, Xiangyong Zeng
- **Copyright**: Copyright © 2025 Chengcai Liu, Siwei Chen, Zejun Xiang, Shasha Zhang, Xiangyong Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06336 (`arXiv:2511.06336v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

`arXiv:2511.06336` is an applied cryptanalysis paper combining rotational-XOR (RX) cryptanalysis of Simon32/64 and Simeck32/64 with empirical deep-learning experiments. This formalization rigorously verifies all formal definitions, cipher and key-schedule structures, algebraic RX-difference propagation laws, combinatorial candidate counts, data-format projection and Bayes-optimal distinguishability theorems, bit-sensitivity identities, and Bayesian key-recovery scoring and complexity bounds from `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical deep-learning measurements reported in Sections 3–6 (trained Keras neural-network accuracies, GPU runtimes, empirical BST/KBST plots, WKR/JWKR response profiles, and 100-trial attack success rates) are experimental outputs rather than mathematical theorems and are outside Lean proof scope.

All Lean declarations reside in `namespace Papers.arxiv_2511_06336` and are exported through `Papers/arxiv_2511_06336.lean`.

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.BitString`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.dist_eq`, `Cslib.Probability.PMF.dist_map_le`.
- **`CslibFrontier`**: `Cslib.BitString.card`, `Cslib.BitString.add_self`, `Cslib.BitString.add_cancel_left`, `Cslib.BitString.equivBitVec`, `Cslib.Crypto.LubyRackoff.feistelRoundEquiv`, `Cslib.Crypto.LubyRackoff.feistelNetwork`.
- **`Mathlib`**: `hammingNorm`, `hammingDist` (`Mathlib.InformationTheory.Hamming`), `Nat.choose`, `Real.logb`.

## Modules

- `Papers/arxiv_2511_06336/Defs.lean`: Circular rotations `rotl`/`rotr` on `Cslib.BitString n` (proved ring automorphisms compatible with `BitVec.rotateLeft`/`rotateRight` and Hamming-weight invariant), Definitions 1–4 (`DataFormat`, `IsMultiCiphertextFormat`, `rxDiff`, `IsRXPair`, `IsHalfRXDiff`, `halfRXDiffWeightSet`), Simon/Simeck Feistel encryption via `Cslib.Crypto.LubyRackoff.feistelNetwork`, and the Simon (`m = 4` linear) and Simeck (nonlinear) key schedules.
- `Papers/arxiv_2511_06336/RXPropagation.lean`: Deterministic 1-round half RX-difference propagation, determinism and key-independence of Simon's key-schedule RX-differences, concrete counterexample proving key-dependence of Simeck32/64's key-schedule RX-differences (even under zero initial master-key RX-difference), exact half RX-difference counting (`2040` candidates / `8160` experiments), and RX-swap duality across all Table IV candidates.
- `Papers/arxiv_2511_06336/DataFormats.lean`: Zero-key 1- and 2-round backward decryption, data formats `𝒟₁`–`𝒟₈` and multi-ciphertext formats `𝒟₅^k`/`𝒟₇^k`, Bayes-optimal distinguisher accuracy bound via `Cslib.Probability.StatisticalDistance`, statistical-distance equivalence `𝒟₁ ↔ 𝒟₂` and pruning hierarchy for Table V, BST masking invariances, and the exact KBST `KTYPE1 = KTYPE2 / 2` identity.
- `Papers/arxiv_2511_06336/KeyRecovery.lean`: Log-odds scoring properties (`Algorithm 3`), weighted WKR/JWKR Bayesian key-search score minimization and unique subkey identification, exact data-complexity and `log₂` brackets (`2 ^ 15.81`, `2 ^ 16.17`, `2 ^ 20.6`), residual brute-force key-space cardinality (`2 ^ 32`, `2 ^ 51`, `2 ^ 54`), sensitive-bit JWKR table-size reductions (`2 ^ 10`, `2 ^ 16`), and unconditional non-degenerate `n = 16` joint witnesses.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2511_06336` |
| :--- | :--- |
| Table III notations (`main.tex:195-213`) | `rotl`, `rotr`, `rotlRingEquiv`, `equivBitVec_rotl`, `equivBitVec_rotr`, `hammingNorm_rotl` |
| Definition 1: Data Format (`main.tex:219-225`) | `DataFormat` |
| Definition 2: Multi-ciphertext Data Format (`main.tex:229-231`) | `IsMultiCiphertextFormat`, `two_mul_le_of_isMultiCiphertextFormat`, `multiPairFormat`, `isMultiCiphertextFormat_multiPairFormat` |
| Section 2.2: Simon & Simeck ciphers and key schedules (`main.tex:235-249`) | `simonLikeF`, `simonF`, `simeckF`, `feistelEncryptRoundEquiv`, `simonLikeEncrypt`, `simonKeySchedule`, `simonKeySchedule_step`, `simeckKeySchedule`, `simeckKeySchedule_step` |
| Definition 3: RX-difference (`main.tex:255-260`) | `rxDiff`, `IsRXPair`, `rxDiff_eq_iff`, `rxDiff_add`, `rxDiff_rotl`, `rxDiff_mul`, `rxDiff_swap` |
| Definition 4: Half RX-difference & 1-round propagation (`main.tex:262-266`) | `IsHalfRXDiff`, `halfRXDiffWeightSet`, `rxDiff_simonLikeF_of_zero`, `feistelEncryptRoundEquiv_rxDiff_of_halfRX` |
| Section 3: Candidate counts `2040` / `8160` (`main.tex:276, 283`) | `card_hammingNorm_eq`, `card_halfRXDiffWeightSet`, `card_halfRXDiff_weight_one_or_two`, `simonSimeck_halfRXDiff_candidates_card` |
| Table IV: Top six Simon32/64 & Simeck32/64 candidates (`main.tex:296-314`) | `halfRXSwap`, `halfRXSwap_involutive`, `halfRXSwap_mem_weightSet`, `table4_simon_candidates_and_duality`, `table4_simeck_candidates_and_duality` |
| Sections 3–4 & Table V: Zero-key decryption, `𝒟₁`–`𝒟₈`, `𝒟₅²⁸`, `𝒟₇³⁶` (`main.tex:274, 346-382`) | `zeroKeyDecrypt1`, `zeroKeyDecrypt2`, `rxDiff_zeroKeyDecrypt1_snd`, `formatD1`–`formatD8`, `formatD5Multi`, `formatD7Multi`, `projD1ToD2_formatD1`, `liftD2ToD1_formatD2`, `dist_formatD1_eq_formatD2`, `dist_format_pruning_hierarchy` |
| Tables I & VIII: TPR, TNR, accuracy (`main.tex:117-139, 472-480`) | `distinguisherTPR`, `distinguisherTNR`, `distinguisherAccuracy`, `distinguisherAccuracy_le_bayesOptimal`, `exists_bayesOptimal_distinguisher` |
| Sections 4.1 & 6: BST (`TYPE1`–`TYPE3`) & KBST (`KTYPE1`/`KTYPE2`) (`main.tex:325-330, 603-605`) | `singleBitMask`, `bstType1`–`bstType3`, `formatD4_bst_left_invariant`, `rxDiff_matched_mask_invariant`, `kbstKType1MaskPMF`, `kbstKType1`, `kbstKType2`, `kbst_ktype1_eq_half_ktype2` |
| Section 5 & Algorithm 3: `BayesianKeySearch` scoring (`main.tex:493-524`) | `logOdds`, `logOdds_one_sub`, `logOdds_strictMonoOn`, `logOdds_pos_iff`, `sum_logOdds_eq_logb_prod`, `bayesianKeyScore`, `bayesianKeyScore_nonneg`, `bayesianKeyScore_eq_zero_iff`, `bayesianKeyScore_minimized_at_trueKey`, `bayesianKeyScore_unique_minimizer` |
| Section 6: Simon linear vs. Simeck nonlinear key-schedule RX propagation (`main.tex:595`) | `simonKeyRXDiffRec`, `simonKeySchedule_rxDiff_eq`, `simonKeySchedule_rxDiff_key_independent`, `simonKeySchedule_related_subkey_unique`, `simeckKeySchedule_rxDiff_step`, `simeckKeySchedule_rxDiff_not_key_independent` |
| Tables II & Sections 5–6: Attack complexities & JWKR reduction (`main.tex:150-184, 576-666`) | `chosenPlaintextCount`, `simon_attack_data_complexity`, `simeck_attack_data_complexity`, `jwkr_full_runtime_projection`, `consistentKeys`, `card_consistentKeys`, `simeckSensitiveBits5`, `simeckSensitiveBits8`, `attack_keyspace_and_jwkr_reduction` |
| Joint non-vacuity witnesses (`n = 16`) | `nonvacuity_halfRX_and_multiCiphertext`, `nonvacuity_bayesianKeyScore_unique` |

## Formalization Notes

- **Cipher round functions and diagrams (`main.tex:238-249`, `arXiv:2511.06336`):** Section 2.2 defers the round functions of Simon32/64 and Simeck32/64 and the key schedule of Simeck32/64 to `fig/simon.pdf` and `fig/simeck.pdf`, which are not bundled in the staged source. Following the paper's explicit citations to Beaulieu et al. (2013) and Yang et al. (2015), the formalization uses the standard round functions `f_Simon(x) = ((x ⋘ 1) ⊙ (x ⋘ 8)) ⊕ (x ⋘ 2)` and `f_Simeck(x) = (x ⊙ (x ⋘ 5)) ⊕ (x ⋘ 1)` and Simeck's key schedule `k_{i+4} = k_i ⊕ f_Simeck(k_{i+1}) ⊕ c_i`, parameterized over general round-constant schedules `c : ℕ → BitString n`.
- **Data format `𝒟₃` specification (`main.tex:346-347` vs. Table V `main.tex:361`, `arXiv:2511.06336`):** The inline prose tuple at `main.tex:346-347` writes `(Δ_R^r, C_L^r ⋘ λ, C_R^r, Δ_R^{(r-1)}, Δ̲_R^{(r-2)})`, whereas the immediately following sentence (`main.tex:347`) and Table V (`main.tex:361`) specify `(Δ_R^r, C_R^r ⋘ λ, C'_R^r, Δ_R^{(r-1)}, Δ̲_R^{(r-2)})` after removing the left-branch components `Δ_L^r, C_L^r ⋘ λ, C'_L^r` from `𝒟₁`. `formatD3` follows Table V and `main.tex:347`, yielding the exact component projection chain `𝒟₁ → 𝒟₃ → {𝒟₄, 𝒟₅}`.
- **Algorithm 3 (`BayesianKeySearch`) pseudocode conventions (`main.tex:493-524`, `arXiv:2511.06336`):** In Algorithm 3, Line 3 (`main.tex:502`) writes the outer loop range as `{0, …, m - 1}` while the input/output specification (`main.tex:496-497`) specifies `l` key-search iterations producing `l × n` candidates, and Line 7 (`main.tex:510`) writes `w_k ← ∑_{i=1}^n v_{i,k}` after computing log-odds `w_{i,k} = log₂(v_{i,k}/(1-v_{i,k}))` on Line 6 (`main.tex:508`). The formalization states the properties of `logOdds` (`main.tex:508`) and the weighted WKR distance `bayesianKeyScore` (`main.tex:516`) directly for arbitrary sample count `m` and positive standard deviations `σ_d > 0`.
- **Logarithmic complexity rounding (`main.tex:576, 599, 653, 665`, `arXiv:2511.06336`):** Exact chosen-plaintext counts and runtimes are proved alongside tight `Real.logb 2` intervals matching the paper's two-decimal reports (`15.80 < log₂(57344) < 15.81` for `2 ^ 15.81`; `16.166 < log₂(73728) < 16.171` for `2 ^ 16.17`; `20.6 < log₂(1638400) < 20.67` for `2 ^ 20.6`).
