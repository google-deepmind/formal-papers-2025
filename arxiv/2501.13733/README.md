# Post-Quantum Stealth Address Protocols (`arXiv:2501.13733`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, theorems, and
post-quantum stealth address protocols (MLWE SAP, RLWE SAP, and LWE SAP) from *Post-Quantum
Stealth Address Protocols* by Marija Mikić, Mihajlo Srbakoski, and Strahinja Praška.

## Source & Attribution

- **Title**: *Post-Quantum Stealth Address Protocols*
- **Author(s)**: Marija Mikić, Mihajlo Srbakoski, Strahinja Praška
- **Copyright**: Copyright © 2025 Marija Mikić, Mihajlo Srbakoski, Strahinja Praška (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13733 (`arXiv:2501.13733v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition (Definitions 1–23), algorithm (Algorithms 1–5), theorem (Theorems 1–2),
the Fujisaki–Okamoto correctness transfer (`main.tex:460`), and the three stealth address protocols
(Sections 4 and 5.3–5.5: view-tag collision analysis, MLWE SAP, RLWE SAP, and LWE SAP) in
`main.tex` is formalized in `namespace Papers.arxiv_2501_13733`.

Section 6 (`main.tex:530-620`) reports empirical Rust implementation runtime measurements on a
MacBook Air M2; those hardware benchmarks are empirical software measurements rather than
mathematical theorems and are out of scope for formal proof.

## Module Structure

| Module | Source Coverage | Summary |
| --- | --- | --- |
| [`Papers/arxiv_2501_13733.lean`](Papers/arxiv_2501_13733/) | Root export | Re-exports all five modules below. |
| [`LatticeProblems.lean`](Papers/arxiv_2501_13733/LatticeProblems.lean) | Sec. 3, Defs. 1–14 (`main.tex:79-203`) | Euclidean & ideal lattices, SVP/`SVP_γ`, SIS, LWE, RLWE, MLWE, upstream links. |
| [`Compression.lean`](Papers/arxiv_2501_13733/Compression.lean) | Sec. 5.1, Defs. 15–21, Thm. 1 (`main.tex:256-335`) | Modular reductions, `‖·‖_∞`, rounding, `B_η`, `Compress_q`/`Decompress_q`, Theorem 1. |
| [`Kyber.lean`](Papers/arxiv_2501_13733/Kyber.lean) | Sec. 5.2, Algs. 1–5, Defs. 22–23, Thm. 2, FO (`main.tex:336-461`) | `Kyber.CPA`, Theorem 2 (coupled & idealized models), `Kyber.CCA`, FO transfer. |
| [`KyberCounterexample.lean`](Papers/arxiv_2501_13733/KyberCounterexample.lean) | Thm. 2 literal statement (`main.tex:406-416`) | Counterexample showing actual `Kyber.CPA` fails literal independent-`ψ_d` bound at `q = 8`. |
| [`StealthAddress.lean`](Papers/arxiv_2501_13733/StealthAddress.lean) | Secs. 4, 5.3–5.5 (`main.tex:205-251, 462-529`) | View tags, viewing-key scan, MLWE SAP, RLWE SAP, LWE SAP correctness & bounds. |

## Paper-to-Lean Correspondence

### Section 3: Lattice Preliminaries and Hardness Assumptions (`LatticeProblems.lean`)

| Paper Item | Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2501_13733.*`) |
| --- | --- | --- |
| Def. 1 (Lattice & Basis) | L85–102 | `latticeOfBasis`, `IsLatticeBasis`, `rank_le_dim_of_isLatticeBasis`, `discreteTopology_latticeOfBasis` |
| Def. 2 (Ideal) & Ideal Lattice | L104–120 | `PolyRing`, `RingIdeal`, `coeffEmbedding`, `idealLattice`, `discreteTopology_idealLattice` |
| Def. 3 (SVP) & Def. 4 (`SVP_γ`) | L124–138 | `IsSVPSolution`, `exists_svp_solution`, `IsApproxSVPSolution`, `isApproxSVPSolution_of_isSVPSolution` |
| Def. 5 (`SIS_{n,q,β,m}`) | L140–150 | `IsSISSolution`, `exists_sis_solution` |
| Def. 6 (LWE Distribution), Def. 7 (Search LWE), Def. 8 (Decision LWE) | L152–173 | `lweDistribution`, `lweSamples`, `lweSamples_bind_eq_realGame`, `searchLWEAdvantage`, `decisionLWEAdvantage`, `DecisionLWEHard`, `decisionLWEAdvantage_uniform_noise_eq_zero` |
| Def. 9 (RLWE Distribution), Def. 10 (Search RLWE), Def. 11 (Decision RLWE) | L175–188 | `rlweDistribution`, `searchRLWEAdvantage`, `decisionRLWEAdvantage`, `DecisionRLWEHard` |
| Def. 12 (Module-LWE Distribution), Def. 13 (Search MLWE), Def. 14 (Decision MLWE) | L190–203 | `mlweDistribution`, `rlweDistribution_map_equiv_mlweDistribution_one`, `searchMLWEAdvantage`, `decisionMLWEAdvantage`, `DecisionMLWEHard` |
| Non-degenerate witness | Sec. 3 | `witness_lattice_basis_and_svp` |

### Section 5.1: Kyber Arithmetic and Compression (`Compression.lean`)

| Paper Item | Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2501_13733.*`) |
| --- | --- | --- |
| Def. 15 (`mod q`) & Def. 16 (`mod^+ q`) | L258–276 | `modReduction`, `modReductionVal`, `symMod`, `symMod_cast_zmod`, `symMod_mem_Ioc`, `symMod_odd_bounds` |
| Infinity Norm (`‖·‖_∞`, prose) | L278–280 | `zmodInfNorm`, `polyInfNorm`, `polyVecInfNorm`, `polyVecInfNorm_le_iff_inInfNormBound` |
| Def. 17 (`⌈x⌉`) & Def. 18 (`⌈x⌋`) | L282–297 | `ceilRat`, `isLeast_ceilRat`, `roundNearest`, `isLeast_roundNearest`, `roundNearest_natDiv_eq_roundDiv` |
| Def. 19 (Centered Binomial `B_η`) | L299–316 | `centeredBinomial`, `centeredBinomialPoly`, `centeredBinomialVec`, `mem_support_centeredBinomial_iff`, `map_neg_eval_centeredBinomial` |
| Def. 20 (`Compress_q`) & Def. 21 (`Decompress_q`) | L318–326 | `compress`, `decompress`, `compressPoly`, `decompressPoly`, `compressVec`, `decompressVec`, `compress_eq_roundNearest`, `decompress_eq_roundNearest` |
| Theorem 1 (Compression rounding error) | L328–335 | `theorem_1_compress_decompress_error_le`, `polyInfNorm_decompressPoly_compressPoly_sub_le`, `polyVecInfNorm_decompressVec_compressVec_sub_le`, `two_pow_lt_iff_lt_ceil_logb_two`, `compress_decompress_of_lt_ceil_logb` |
| Non-degenerate witness | Sec. 5.1 | `witness_kyber_compression_bounds` |

### Section 5.2: Kyber.CPA, Theorem 2, and Kyber.CCA (`Kyber.lean`, `KyberCounterexample.lean`)

| Paper Item | Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2501_13733.*`) |
| --- | --- | --- |
| Kyber parameters (`512`, `768`, `1024`) | L305, 349 | `KyberParams`, `kyber512`, `kyber768`, `kyber1024`, `KyberParams.toMLKEMParams` |
| Algs. 1–3 (`Kyber.CPA.{KeyGen,Enc,Dec}`) | L355–392 | `kyberCPAKeyGenDet`, `kyberCPAKeyGenSeeded`, `kyberCPAEncDet`, `kyberCPAEncSeeded`, `kyberCPADec`, `kyberCPAPKE` |
| Def. 22 (`(1 - δ)`-correct PKE) | L394–404 | `PKEOneMinusDeltaCorrect`, `pkeOneMinusDeltaCorrect_iff_deltaCorrect` |
| Theorem 2 (Exact coupled-error form) | L406–416 | `kyberCPA_decrypt_encrypt_phase`, `kyberCPA_decrypt_encrypt_eq_of_noise_lt`, `kyberCPAActualNoiseBound`, `theorem_2_kyberCPA_actual_correctness` |
| Theorem 2 (Idealized independent-`ψ_d` model) | L406–416 | `psiScalarDist`, `psiPolyDist`, `psiVecDist`, `kyberIdealNoiseSample`, `kyberIdealDelta`, `kyberIdealAdditivePKE`, `theorem_2_idealized_additive_model` |
| Theorem 2 literal counterexample | L406–416 | `kyberCounterexampleParams`, `kyberIdealDelta_counterexample`, `kyberRealFailProb_counterexample`, `theorem_2_literal_counterexample` |
| Algs. 4–5 (`Kyber.CCA.{Enc,Dec}`) | L420–453 | `KyberCCASecretKey`, `kyberCCAEncapsDet`, `kyberCCADecaps`, `kyberCCADecaps_encapsDet_eq`, `kyberCCADecaps_of_reencrypt_ne` |
| Def. 23 (`(1 - δ)`-correct KEM) | L456–458 | `KEMOneMinusDeltaCorrect`, `kemOneMinusDeltaCorrect_iff_fail_le`, `kemOneMinusDeltaCorrect_zero_of_correct` |
| FO correctness transfer | L460 | `fo_oneMinusDeltaCorrect_of_pke_deltaCorrect`, `kyberCCA_oneMinusDeltaCorrect_of_cpa` |
| Non-degenerate witness | Sec. 5.2 | `witness_kyber512_cpa_and_cca_recovery` |

### Sections 4 & 5.3–5.5: Post-Quantum Stealth Address Protocols (`StealthAddress.lean`)

| Paper Item | Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2501_13733.*`) |
| --- | --- | --- |
| Sec. 4 Announcements & view-tag false positives | L62, 238–242 | `StealthAnnouncement`, `viewTag_false_positive_rate`, `viewTag_one_byte_false_positive_rate` |
| Sec. 5.3 MLWE SAP (Steps 1–10) | L462–504 | `MLWESAPMetaAddress`, `MLWESAPRecipientKeys`, `mlweSAPStealthPK`, `mlweSAPStealthSK`, `mlweSAPNoise`, `mlweSAPScanViewKey`, `mlweSAP_key_consistency`, `mlweSAP_stealthPK_eq_moduleLWESample`, `mlweSAP_noise_bound`, `mlweSAP_deterministic_correctness`, `mlweSAP_prob_correctness` |
| Sec. 5.4 RLWE SAP | L506–517 | `rlweSAPStealthPK`, `rlweSAPStealthSK`, `rlweSAPScanViewKey`, `rlweSAP_key_consistency`, `rlweSAP_eq_moduleSISMap_rank_one`, `rlweSAP_prob_correctness` |
| Sec. 5.5 LWE SAP | L518–529 | `lweSAPStealthPK`, `lweSAPStealthSK`, `lweSAPScanViewKey`, `lweSAP_key_consistency`, `lweSAP_prob_correctness` |
| Non-degenerate Kyber512 witness | Sec. 5.3 | `witness_mlweSAP_kyber512_end_to_end` |

## Upstream Reuse

The formalization reuses canonical definitions and theorems from `Mathlib` and `CslibFrontier` / `Cslib`:

- `Mathlib.Data.ZMod.ValMinAbs` (`ZMod.valMinAbs`, `ZMod.natAbs_valMinAbs_le`, `ZMod.natAbs_min_of_le_div_two`)
- `Mathlib.Algebra.Module.ZLattice.Basic` (`ZLattice.module_discrete_of_finite`)
- `CslibFrontier.Foundations.Algebra.Negacyclic` (`Cslib.Algebra.Negacyclic.negacyclicMul`, `rotMatrix`)
- `CslibFrontier.Crypto.Computational.SIS.Basic`, `Module`, `Ell2`, `MLKEM.Compress`, `MLKEM.KPKE` (`MLKEM.roundDiv`, `MLKEM.compress`, `MLKEM.decompress`, `MLKEM.samplePolyCBD`, `MLKEM.sampleVecCBD`, `MLKEM.natAbs_valMinAbs_decompress_compress_sub_le`, `MLKEM.compress_one_decompress_one_add`, `ModuleSIS.moduleSISMap`, `ModuleSIS.inInfNormBound`, `SIS.IsEll2Solution`)
- `CslibFrontier.Crypto.Computational.LWE.Basic`, `Module` (`LWE.realGame`, `ModuleLWE.sample`)
- `CslibFrontier.Crypto.Computational.Lattice.ShortestVector` (`SVP.IsSolution`)
- `CslibFrontier.Crypto.Computational.Encryption.KEM` (`KEM`, `KEM.Correct`)
- `CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin` (`ExplicitCoinPKE`, `ExplicitCoinPKE.DeltaCorrect`, `msgFailProb`, `keyPairMaxFailProb`)
- `CslibFrontier.Languages.Probabilistic.{CenteredBinomial,Expect,Vector}` and `CslibFrontier.Probability.PMF.{Event,EventBind,Uniform}`

## Formalization Notes

The following discrepancies in the compiled source of `arXiv:2501.13733v1` (`main.tex`) were identified and resolved with kernel-checked witnesses under standard Lean axioms:

1. **Definition 16 (`main.tex:264-275`, symmetric modular reduction `mod^+ q`)**:
   - The displayed piecewise formula `r` if `r ≤ q/2` else `r - q` (`main.tex:268-272`) implicitly assumes its input `r` is already reduced into `[0, q)`; on unreduced integers `r ∈ ℤ` it fails to land in `(-q/2, q/2]` (witnessed at `q = 4`, `r = 8` and `r = -4` by `Papers.arxiv_2501_13733.symMod_literal_unreduced_counterexample`).
   - The accompanying prose for odd `q` (`main.tex:275`) prints `(q - 1)/2 ≤ r' < (q - 1)/2`, which is empty for every `q` (witnessed by `Papers.arxiv_2501_13733.symMod_odd_prose_range_empty`), instead of `-(q - 1)/2 ≤ r' ≤ (q - 1)/2`.
   - `Papers.arxiv_2501_13733.symMod` implements the intended canonical symmetric representative via `ZMod.valMinAbs` and proves agreement with the piecewise formula on `[0, q)` (`symMod_eq_piecewise_of_mem_range`) and the sharp odd-modulus range (`symMod_odd_bounds`).

2. **Definitions 22 and 23 (`main.tex:400, 457`, `(1 - δ)`-correctness threshold)**:
   - Both definitions write `≥ δ` for `(1 - δ)`-correctness rather than `≥ 1 - δ` (witnessed at `δ = 1` on trivial schemes by `Papers.arxiv_2501_13733.pkeCorrectness_literal_ge_delta_discrepancy` and `Papers.arxiv_2501_13733.kemCorrectness_literal_ge_delta_discrepancy`).
   - Using the intended threshold `≥ 1 - δ`, `PKEOneMinusDeltaCorrect` is proved equivalent to upstream `ExplicitCoinPKE.DeltaCorrect` (`pkeOneMinusDeltaCorrect_iff_deltaCorrect`), and `KEMOneMinusDeltaCorrect` transfers through the Fujisaki–Okamoto transform (`fo_oneMinusDeltaCorrect_of_pke_deltaCorrect`).

3. **Theorem 2 (`main.tex:406-416`, `Kyber.CPA` correctness with independent `ψ_d` noise)**:
   - Following the standard Kyber heuristic (Bos et al. 2018), Theorem 2 replaces the actual compression errors `c_t, c_u, c_v` produced by Algorithms 1–2 with independent uniform rounding draws `ψ_{d_t}^k, ψ_{d_u}^k, ψ_{d_v}`. Taken literally as a theorem about actual `Kyber.CPA` for arbitrary parameters satisfying the stated hypotheses (`k, d_t, d_u, d_v > 0`, `n = 2^{n' - 1}`, `d_t, d_u, d_v < ⌈log₂ q⌉`), this statement is false: at `kyberCounterexampleParams = (n = 1, q = 8, k = 1, η = 1, d_t = d_u = d_v = 2)`, the idealized independent-`ψ_d` probability `kyberIdealDelta` equals `1117 / 4096` (`kyberIdealDelta_counterexample`), whereas the actual expected worst-message decryption failure probability of `Kyber.CPA` is `159 / 512 = 1272 / 4096 > 1117 / 4096` (`kyberRealFailProb_counterexample`, `Papers.arxiv_2501_13733.theorem_2_literal_counterexample`).
   - Both sharp true statements are proved unconditionally: `theorem_2_kyberCPA_actual_correctness` for actual `Kyber.CPA` with exact coupled compression errors, and `theorem_2_idealized_additive_model` for the idealized independent-`ψ_d` additive model `kyberIdealAdditivePKE`. Because all downstream results (Algorithms 4–5, the FO transfer `kyberCCA_oneMinusDeltaCorrect_of_cpa`, and MLWE/RLWE/LWE SAP) depend only on abstract `(1 - δ)`-correctness, every downstream claim holds unconditionally.

4. **Algorithm 5 prose vs. pseudocode (`main.tex:437` vs. `main.tex:448`)**:
   - The prose preceding Algorithm 5 writes the implicit-rejection fallback as `H(z, c)`, whereas Algorithm 5 line 8 computes `H(z, H(c))`. `kyberCCADecaps` follows Algorithm 5 line 8 (`Hz sk.z (Hc c)`).

5. **Section 5.5 symbol overloading (`main.tex:528`)**:
   - Section 5.5 uses `k` for both the matrix dimension (`A ∈ ℤ_q^{k × k}`) and the spending secret key (`k ∈ ℤ_q^k`). `StealthAddress.lean` disambiguates these as dimension `d` and secret vector `sk`.
