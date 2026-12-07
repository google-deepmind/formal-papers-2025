# Formalization of "More Efficient Stealth Address Protocol" (`arXiv:2504.06744`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a Lean 4 (`v4.36.0`) formalization of the mathematical definitions,
lattice-cryptographic primitives, Kyber/ML-KEM foundations, and the **Efficient Curvy** hybrid
stealth address protocol (Sections 3 and 4) from:

> Marija Mikić, Mihajlo Srbakoski, and Strahinja Praška,
> *More Efficient Stealth Address Protocol*, `arXiv:2504.06744` (April 2025).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing canonical carriers and results from `Mathlib` and `CslibFrontier`. Section 5
of the paper reports empirical Rust benchmark timings (5,000–80,000 announcements) and is outside
the scope of mathematical proof; the mathematical view-tag filtering probability underlying the
registry-scanning speedup (`1/256` for a 1-byte view tag) is formalized directly.

## Source & Attribution

- **Title**: *More Efficient Stealth Address Protocol*
- **Author(s)**: Marija Mikic, Mihajlo Srbakoski, Strahinja Praska
- **Copyright**: Copyright © 2025 Marija Mikic, Mihajlo Srbakoski, Strahinja Praska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06744 (`arXiv:2504.06744v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Source scope (`main.tex`) | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2504_06744.LatticeFoundations` | Section 3 (lines 73–160) | Quotient rings `R`, `R_q`, lattices, ideal lattices, `SVP`, `SVP_γ`, `SIS`, Module-LWE distribution, `Search-MLWE`, and `Decision-MLWE` |
| `Papers.arxiv_2504_06744.ModularAndKyber` | Sections 4.1–4.2 (lines 165–246) | Modular & symmetric modular reduction, infinity norms, tie-down rounding, `B_η`, Kyber compression/decompression bounds, Kyber512/768/1024, decryption noise with `c_t`, IND-CPA & FO IND-CCA recalls, and KEM `(1 - δ)`-correctness |
| `Papers.arxiv_2504_06744.EfficientCurvy` | Section 4.3 (lines 248–301) | Efficient Curvy protocol Steps 1–10, key-pair consistency, deterministic & probabilistic `(1 - δ)` correctness, view-tag false-positive rate `2^(-v)`, view-only scanning, exact & PPT Discrete Logarithm reductions, non-post-quantum oracle break, recipient unlinkability, and off-chain hash commitments |
| `Papers.arxiv_2504_06744.Witnesses` | Intended-domain verification | Concrete non-degenerate witnesses on the elliptic curve `E : y² = x³ + 3` over `𝔽₇` (prime order `13`), ML-KEM at `q = 3329`, a prime-order Schnorr group (`p = 23, q = 11`), and rank-2 lattice / SVP / SIS instances |
| `Papers.arxiv_2504_06744` | Package root | Public re-export of all four modules |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2504_06744`.

| Paper item (`main.tex:line`) | Lean declaration(s) | Upstream carrier(s) reused |
| :--- | :--- | :--- |
| §3.1 `R = ℤ[x]/(x^n+1)`, `R_q` (`main.tex:81`) | `PolyRing`, `PolyRingMod`, `IsPowerOfTwo`, `isPowerOfTwo_two_pow`, `isPowerOfTwo_ne_zero`, `polyRingEquiv`, `polyRingModEquiv` | `Cslib.Negacyclic`, `Cslib.Crypto.negacyclicEquiv` |
| Def. 1 Lattice & discreteness (`main.tex:86-97`) | `IsLatticeBasis`, `basisLattice`, `rank_le_dim_of_isLatticeBasis`, `mem_basisLattice_iff`, `basisLattice_discreteTopology` | `EuclideanSpace`, `Submodule.span`, `Mathlib.Algebra.Module.ZLattice.Basic` |
| Def. 2 Ideal & ideal lattice (`main.tex:101-104`) | `RingIdeal`, `ringIdeal_closure_properties`, `coeffEmbedding`, `idealLattice`, `idealLattice_discreteTopology` | `Ideal`, `Cslib.Negacyclic` |
| Def. 3 `SVP` (`main.tex:110-112`) | `IsSVPSolution`, `isSVPSolution_iff_norm_eq_minimum`, `exists_isSVPSolution` | `Cslib.Crypto.SVP.IsSolution`, `ZLattice.minimum` |
| Def. 4 `SVP_γ` (`main.tex:116-118`) | `IsApproxSVPSolution`, `isApproxSVPSolution_of_isSVPSolution` | `Cslib.Crypto.SVP.IsSolution` |
| Def. 5 `SIS_{n,q,β,m}` (`main.tex:122-127`) | `IsSISSolution`, `isSISSolution_iff_column_sum`, `exists_isSISSolution` | `Cslib.Crypto.SIS.IsEll2Solution`, `Cslib.Crypto.SIS.exists_isEll2Solution` |
| Def. 6 Module-LWE distribution (`main.tex:146-148`) | `mlweSingleSample`, `mlweSingleSample_apply`, `mlweIndependentSamples_eq_matrixLaw` | `Cslib.innerPoly`, `Cslib.Crypto.ModuleLWE.sample` |
| Def. 7 `Search-MLWE` (`main.tex:150-152`) | `searchMLWEExperiment`, `searchMLWEAdvantage`, `searchMLWEAdvantage_uniform_noise` | `Cslib.Crypto.ModuleLWE.sample`, `Cslib.Crypto.Game.succProbability` |
| Def. 8 `Decision-MLWE` (`main.tex:155-157`) | `DecisionMLWE`, `decisionMLWEAdvantage` | `Cslib.Crypto.DecisionModuleLWE`, `Cslib.Crypto.ModuleLWE.advantage` |
| Def. 9 Modular reduction (`main.tex:169-171`) | `modRed`, `modRedNat`, `modRedNat_spec`, `modRedNat_unique` | `ZMod`, `ZMod.val` |
| Def. 10 Symmetric mod reduction (`main.tex:173-185`) | `symModRed`, `symModRedInt`, `symModRed_eq_piecewise`, `symModRed_range_even`, `symModRed_range_odd` | `ZMod.valMinAbs` |
| §4.1 Infinity norms & rounding (`main.tex:188, 193-195`) | `zmodInfNorm`, `polyInfNorm`, `vecInfNorm`, `roundHalfDown`, `roundHalfDown_eq_roundDiv_of_odd` | `ZMod.valMinAbs`, `Cslib.Crypto.MLKEM.roundDiv`, `Cslib.Crypto.ModuleSIS.inInfNormBound` |
| Def. 11 Centered binomial `B_η` (`main.tex:197-209`) | `centeredBinomial`, `mem_support_centeredBinomial_iff`, `centeredBinomial_eq_sum_bernoulli`, `cbdVecLaw` | `Cslib.ProbComp.sampleCenteredBinomial`, `Cslib.Crypto.MLKEM.cbdLaw` |
| §4.2.1 Compression error bound (`main.tex:222-230`) | `compressVec`, `decompressVec`, `kyber_compress_decompress_error_le`, `kyber_compress_decompress_error_le_roundHalfDown`, `kyber_compressPoly_decompressPoly_error_le`, `kyber_compressVec_decompressVec_error_le` | `Cslib.Crypto.MLKEM.{compress,decompress,natAbs_valMinAbs_decompress_compress_sub_le}` |
| §4.2.2 Kyber params, noise, CPA/CCA (`main.tex:232-246`) | `kyber512`, `kyber768`, `kyber1024`, `kyberDecryptionNoiseWithCt`, `kyber_decrypt_phase_with_ct`, `kyber_pke_decrypt_eq_of_noise_lt_quarter`, `kyber_kem_decaps_eq_of_noise_lt_quarter`, `kyber_pke_cpaAdvantage_le`, `kyber_pke_indCPA_of_decisionModuleLWEWith`, `kyber_fujisakiOkamoto_romINDCCA`, `IsOneMinusDeltaCorrect` | `Cslib.Crypto.MLKEM.*`, `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.INDCPA.romINDCCA` |
| §4.3 Protocol Steps 1–10 & identity (`main.tex:252-290`) | `KEMScheme`, `KEMScheme.ofMLKEM`, `StealthMetaAddress`, `RecipientSecret`, `ViewingMaterial`, `Announcement`, `senderDeriveStealthPub`, `recipientDeriveStealthKey`, `scanAnnouncement`, `scanRegistry`, `stealth_keypair_consistency`, `scanAnnouncement_of_decaps_eq`, `scanRegistry_mem_of_honest_announcement` | `Cslib.Crypto.MLKEM.{kemKeyGen,kemEncaps,kemDecaps}` |
| §4.3 End-to-end correctness (`main.tex:239, 244, 254-290`) | `mlkem_efficientCurvy_correct_of_noise_le`, `mlkem_efficientCurvy_correct_of_noise_lt_quarter`, `efficientCurvy_prob_correctness_ge_one_sub_delta` | `Cslib.Crypto.MLKEM.kemDecaps_encrypt_of_noise_le` |
| §4.3 & §5 View-tag false-positive rate (`main.tex:269, 278, 318, 341`) | `prefixViewTag`, `viewTag_false_positive_prob`, `oneByte_viewTag_false_positive_prob` | `PMF.uniformOfFintype` |
| §4.3 View/spend separation & ECDL security (`main.tex:42, 56, 285-287, 330`) | `viewParty_scan_eq_recipient_scan`, `stealthKey_eq_iff_spendKey_eq`, `stealthKeyRecovery_eq_dlAdvantage`, `stealthKeyRecovery_negligible_of_discreteLog`, `discreteLog_oracle_recovers_stealthKey` | `Cslib.Crypto.PrimeOrderGroupFamily`, `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`, `Cslib.Crypto.dlAdvantage` |
| §4.3 Stealth address unlinkability (`main.tex:40, 287`) | `stealthPub_uniform_of_uniform_xof`, `stealthPub_unlinkable_of_uniform_xof`, `stealthPub_unlinkability_advantage_le` | `Cslib.Crypto.uniformOfFintype_bind_smul_add`, `Cslib.Crypto.Game.advantage_triangle` |
| §4.3 Off-chain hash commitment (`main.tex:299-301`) | `OnChainCommitment`, `toOnChainCommitment`, `offChainCommitment_sound` | — |

## Formalization Notes

Three minor statement discrepancies in `main.tex` (`arXiv:2504.06744`)
were clarified during formalization, with compiling counterexample witnesses under standard Lean
axioms in `Papers.arxiv_2504_06744.ModularAndKyber`:

1. **Pre-reduction domain in Definition 10 (`main.tex:173-182`)**: Definition 10 writes the
   piecewise symmetric modular reduction `r' = r` if `r ≤ q/2` and `r - q` if `r > q/2` for
   arbitrary `r ∈ ℤ` rather than first reducing `r` modulo `q` into `{0, …, q - 1}`. Applied
   verbatim to unreduced integers, e.g. `q = 4`, `r = 10` yields `6 > 2` and `r = -5` yields
   `-5 ≤ -2`, falling outside `(-q/2, q/2]` (witnessed by
   `Papers.arxiv_2504_06744.literalUnreducedSymModRed_outside_range_witness`). In the
   formalization, `symModRed` operates on `ZMod q` via Mathlib's `ZMod.valMinAbs` (and
   `symModRedInt` reduces modulo `q` first), recovering the exact intended range `(-q/2, q/2]`
   (`symModRed_range_even`).
2. **Odd-modulus range typo after Definition 10 (`main.tex:184`)**: The prose following
   Definition 10 writes `\frac{q-1}{2} ≤ r' < \frac{q-1}{2}` for odd `q`, which is an empty
   interval for every `q` and `r'` (missing a leading minus sign on the lower bound and using `<`
   instead of `≤` on the upper bound; witnessed by
   `Papers.arxiv_2504_06744.literal_odd_symModRed_range_empty`). The formalization establishes
   the intended symmetric interval `[-(q - 1)/2, (q - 1)/2]` for every odd positive `q`
   (`symModRed_range_odd`), including Kyber's modulus `q = 3329`.
3. **KEM correctness inequality (`main.tex:244`)**: Section 4.2.2 states that Kyber KEM is
   `(1 - δ)`-correct, where `Pr[Decaps(sk, c) = K | ...] ≥ δ` (with `δ < 2⁻¹³⁹` for Kyber512).
   As written, `≥ δ` is missing `1 -` and would be satisfied by a KEM that fails with probability
   `1/2` (witnessed by
   `Papers.arxiv_2504_06744.literal_kem_correctness_ge_delta_counterexample`). The formalization
   defines `IsOneMinusDeltaCorrect` with the standard threshold `Pr[Decaps(sk, c) = K] ≥ 1 - δ`
   (matching Hofheinz–Hövelmanns–Kiltz 2017) and lifts `(1 - δ)`-correctness end-to-end to the
   Efficient Curvy protocol (`efficientCurvy_prob_correctness_ge_one_sub_delta`).
