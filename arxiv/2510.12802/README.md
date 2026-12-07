# Lean 4 Formalization of `arXiv:2510.12802`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Alexander Towell's *"The Beautiful Deception: How 256 Bits Pretend to be Infinity"* (`arXiv:2510.12802`, compiled source `main.tex`). All declarations reside in `namespace Papers.arxiv_2510_12802` across the five modules under `Papers/arxiv_2510_12802/`, compiling `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Beautiful Deception: How 256 Bits Pretend to be Infinity*
- **Author(s)**: Alexander Towell
- **Copyright**: Copyright © 2025 Alexander Towell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12802 (`arXiv:2510.12802v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2510_12802/Defs.lean` | Cryptographic primitives, random-oracle measure, `RandomRelativeTo`, Section 8 `DigestStream` algebra, and basic/extended `LazyDigest` constructions |
| `Papers/arxiv_2510_12802/Kolmogorov.lean` | Kolmogorov complexity bounds, computable reals and Chaitin's `Ω`, Martin-Löf randomness of random oracles, and the constructivist computability dichotomy |
| `Papers/arxiv_2510_12802/Cycles.lean` | Deterministic cycle bounds, finite random-mapping combinatorics, Ramanujan `Q`-function expectations, Gaussian-integral asymptotics, counterexamples, and sharp pigeonhole bounds |
| `Papers/arxiv_2510_12802/Security.lean` | Hash resistance reduction, `OracleDigest` cache/disagreement analysis, `LazyDigest` PRG indistinguishability, XOR security amplification, rekeying, hierarchical, and Keccak sponge pillars |
| `Papers/arxiv_2510_12802/Complexity.lean` | `P = NP` distinguisher and `P ≠ NP` bet, Laplace's demon / computational relativity, computational arrow of time, generation-specification asymmetry, and unconditional witnesses |

## Statement Mapping (`main.tex`)

| Paper Item (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2510_12802.*`) |
|---|---|
| Definition 1 (PPT, `main.tex:72-74`) | `IsPPT`, `IsOraclePPT` |
| Definition 2 (Cryptographic Hash Function, `main.tex:76-89`) | `PreimageResistant`, `KeyedSecondPreimageResistant`, `CryptographicHashFunction`, `collisionResistant_implies_keyedSecondPreimageResistant` |
| Definition 3 (PRF, `main.tex:91-93`) | `PseudorandomFunctionOver`, `PseudorandomFunction` |
| Definition 4 (Random Oracle, `main.tex:95-102`) | `randomOracleMeasure`, `randomOracleMeasure_map_eval`, `randomOracle_consistent`, `randomOracleMeasure_iIndepFun`, `randomOracleMeasure_map_eval_prod` |
| Theorem 1 (Information Content of Pseudorandom Sequences, `main.tex:110-114`) | `information_content_pseudorandom_sequence`, `information_content_pseudorandom_sequence_log`, `information_content_lazyDigest` |
| Lemma 1 (Cycle Length Bounds, `main.tex:122-129`) | `one_le_rhoCycleLength`, `rhoCycleLength_le_card`, `rhoLength_le_card`, `rhoCycleLength_bounds_bitString`, `rhoCycleLength_const_eq_one`, `exists_full_cycle_bitString`, `expectedRhoLength_eq_sum`, `expectedCycleLength_eq_half_add_one`, `tendsto_expectedRhoLength_div_sqrt`, `tendsto_expectedCycleLength_div_sqrt`, `tendsto_expectedCycleLength_two_pow_div_sqrt`, `not_tendsto_expectedCycleLength_two_pow_div_sqrt_pi_div_two`, `expectedCycleLength_two_lt_sqrt_pi` |
| Sec. 3 (`OracleDigest`, `main.tex:135-169`) | `oracleDigest_cache_card_le_length`, `oracleDigest_cache_length_le_queries`, `oracleDigest_independent_agreement_prob`, `deterministic_prefix_agreement_prob` |
| Theorem 2 (Computational Indistinguishability, `main.tex:207-211`) | `lazyDigestBlockPrefix_indistinguishable`, `lazyDigestBlockPrefix_prg`, `lazyDigestBytePrefix_indistinguishable`, `lazyDigestBytePrefix_prg` |
| Observation 1 (Cycle after `2^256` queries, `main.tex:219-221`) | `not_eventuallyPeriodic_counterMode_lazyDigest`, `exists_no_repeat_two_pow_queries`, `exists_repeat_two_pow_succ_queries`, `exists_byte_repeat_257` |
| Sec. 5 & 7.3–7.5 (Extended Constructions, `main.tex:231-297`, `424-490`) | `hierarchicalLazyDigest`, `hierarchical_index_reconstruct`, `hierarchical_domain_separation`, `rekeyingLazyDigest`, `rekeying_index_reconstruct`, `rekeying_forward_security`, `spongeLazyDigest`, `sponge_xof_prefix_consistent`, `shake256_rate_and_capacity`, `sponge_collision_requires_capacity_or_inner_event`, `ultraSecureLazyDigest`, `ultraSecure_indistinguishable_of_any` |
| Theorem 3 (Random Oracles as Uncomputable Objects, `main.tex:345-352`) | `IsComputableReal`, `countable_setOf_isComputableReal`, `volume_setOf_isComputableReal`, `not_isComputableReal_chaitinOmega`, `ae_randomOracle_isMartinLofRandom`, `ae_randomOracle_uncomputable_and_incompressible` |
| Theorem 4 (XOR Security Amplification, `main.tex:412-414`) | `xor_uniform_of_exists_uniform`, `prf_advantage_xorFinitePRF_eq`, `xorMultiHash_indistinguishable_prf`, `stream_xor_indistinguishable_left`, `stream_xor_indistinguishable_right` |
| Sec. 8 (Algebra of Operations, `main.tex:506-550`) | `DigestStream`, `streamXor`, `streamSlice`, `streamTransform`, `streamTruncate`, `streamSample`, `streamFold` and algebraic laws |
| Theorem 5 (The Constructivist Equivalence, `main.tex:626-634`) | `constructivist_computability_dichotomy` |
| Theorem 6 (If `P = NP`, `LazyDigest` is distinguishable, `main.tex:664-670`) | `generatorImage_mem_NP`, `exists_polyTime_distinguisher_of_SAT_mem_P`, `lazyDigestBlockPrefix_distinguishable_of_SAT_mem_P`, `lazyDigestBytePrefix_distinguishable_of_SAT_mem_P`, `not_SAT_mem_P_of_lazyDigestBytePrefix_indistinguishable`, `exists_polyTime_hash_inverter_of_SAT_mem_P` |
| Theorem 7 (The Computational Arrow of Time, `main.tex:707-748`) | `computational_arrow_of_time`, `trapdoor_temporal_asymmetry` |
| Definition 5 (Computational Relativity of Randomness, `main.tex:753-755`) | `RandomRelativeTo`, `RandomRelativeTo.mono`, `randomRelativeTo_ppt_iff`, `not_randomRelativeTo_unbounded_of_expanding`, `two_theories_separation` |
| Theorem 8 (The Generation-Specification Asymmetry, `main.tex:781-788`) | `generation_query_count`, `specification_query_lower_bound`, `specification_queries_exponential_lower_bound`, `localization_hard_of_prf` |

## Formalization Notes

1. **Expected cycle length vs. expected rho length in Lemma 1 (Cycle Length Bounds, `main.tex:122-129`)**:
   Line 126 of `main.tex` states that for a random $b$-bit state transition function on $N = 2^b$ states, the expected cycle length is $\sqrt{\pi \cdot 2^b / 2}$. In classical random-mapping theory (Flajolet–Odlyzko / Ramanujan's $Q$-function), $\sqrt{\pi \cdot 2^b / 2}$ is the asymptotic expected **rho length** $\mathbb{E}[\mu + \lambda]$ (total steps until the first repeated state), whereas the exact expected **cycle length** satisfies $\mathbb{E}[\lambda] = (\mathbb{E}[\mu + \lambda] + 1) / 2$ and is asymptotically $\sqrt{\pi \cdot 2^b / 8}$ (half as large). Both exact formulas (`expectedRhoLength_eq_sum`, `expectedCycleLength_eq_half_add_one`) and both asymptotic limits (`tendsto_expectedRhoLength_div_sqrt` $\to \sqrt{\pi/2}$, `tendsto_expectedCycleLength_div_sqrt` $\to \sqrt{\pi/8}$, and `tendsto_expectedCycleLength_two_pow_div_sqrt` along $N = 2^b$) are proved in `Cycles.lean`, along with the concrete finite witness at $b = 1$ ($N = 2$) showing $\mathbb{E}[\mu + \lambda] = 3/2$ and $\mathbb{E}[\lambda] = 5/4 < \sqrt{\pi}$ (`expectedCycleLength_two_lt_sqrt_pi`) and the asymptotic refutation `not_tendsto_expectedCycleLength_two_pow_div_sqrt_pi_div_two`.

2. **Unbounded counter-mode `LazyDigest` vs. iterated state-chaining in Observation 1 (`main.tex:219-221`)**:
   Lines 219–221 of `main.tex` state that after at most $2^{256}$ queries, `LazyDigest` must produce a repeated value and enter a cycle. Two points arise for the counter-mode definition `LazyDigest[i] = h(seed || i)[0]` over unbounded $i \in \mathbb{N}$ (`main.tex:176-189`):
   - By the pigeonhole principle, $2^b$ distinct queries can still yield $2^b$ distinct $b$-bit digests with zero repeats (`exists_no_repeat_two_pow_queries`); a guaranteed repeat requires $2^b + 1$ queries for $b$-bit digests (`exists_repeat_two_pow_succ_queries`), or $257$ queries for single-byte outputs (`exists_byte_repeat_257`).
   - More fundamentally, a repeated output byte or repeated $b$-bit digest in unbounded counter mode does not force the stream to enter a periodic cycle, because the index $i \in \mathbb{N}$ continues to advance. `not_eventuallyPeriodic_counterMode_lazyDigest` constructs an explicit computable 256-bit hash function `aperiodicHash` whose counter-mode `LazyDigest` stream is never eventually periodic. Eventual cycling holds for iterated state-chaining $x_{t+1} = h(x_t)$ (proved in `one_le_rhoCycleLength`, `rhoCycleLength_le_card`, `iterate_add_rhoCycleLength`) or modular fixed-width counters.

3. **Standard uniform-PPT cryptographic conventions in Definition 2 (`main.tex:76-89`) and Theorem 4 (`main.tex:404-414`)**:
   - **Keyed hash families and uniform second-preimage challenge (`main.tex:76-89`)**: Definition 2 writes an unkeyed hash function $h : \{0,1\}^* \to \{0,1\}^n$ and states second pre-image resistance for arbitrary $x_1 \in \{0,1\}^*$. In the asymptotic uniform PPT model (`Cslib.Crypto.HashFamily`), an unkeyed deterministic function with any colliding pair cannot be collision-resistant against uniform adversaries that hardcode that pair, and a uniform PPT reduction from collision resistance requires a sampled challenge. Following standard asymptotic conventions, `CryptographicHashFunction` (`Defs.lean`) models a keyed hash family `H k x` with uniformly sampled $n$-bit key `k` and digest length `(H k x).length = k.length`, and `KeyedSecondPreimageResistant` samples `x₁` uniformly from $\{0,1\}^n$ alongside `k`, enabling the exact uniform PPT reduction `collisionResistant_implies_keyedSecondPreimageResistant` (`Security.lean`).
   - **Independent per-component keys in XOR security amplification (`main.tex:404-414`)**: While the illustrative Python snippet `LazyXorMultiHash` (`main.tex:404-410`) passes a single shared `seed` across hash algorithms, Theorem 4 (`main.tex:412-414`) assumes independent hash functions $\{h_1, \dots, h_n\}$. Accordingly, `xorMultiHash`, `xorFinitePRF`, `xorMultiHashRealGame`, and `xorMultiHash_indistinguishable_prf` give each component family `families i` its own independent uniformly sampled $n$-bit key `keys i`, matching the independence hypothesis of Theorem 4.

4. **Formalization scope of Section 10 philosophical statements (`main.tex:626-634`, `707-748`, `781-788`)**:
   Section 10 states informal philosophical theses (constructivist mathematical ontology, thermodynamic analogies, and cosmological metaphors). Our formalization captures their exact mathematical, computability-theoretic, complexity-theoretic, and cryptographic content via `constructivist_computability_dichotomy` (Theorem 5), `computational_arrow_of_time` and `trapdoor_temporal_asymmetry` (Theorem 7, using the standard factor-2 PRG stretch condition `2 * n ≤ 8 * ℓ n` required by `Cslib.Crypto.PseudorandomGenerator.oneWay`), `two_theories_separation` (Definition 5), and `generation_query_count`, `specification_query_lower_bound`, `specification_queries_exponential_lower_bound`, and `localization_hard_of_prf` (Theorem 8). Because cryptographic hypotheses such as `PseudorandomFunctionOver` and `OneWay` imply `P ≠ NP` (`not_SAT_mem_P_of_lazyDigestBytePrefix_indistinguishable`), unconditional non-degenerate witnesses are provided for the concrete stream algebra, extended constructions, random-oracle product measure, and information-theoretic XOR amplification (`witness_digestStream_algebra`, `witness_lazyDigest_constructions`, `witness_randomOracleMeasure_nontrivial`, `witness_xor_uniform_nontrivial`).

## Upstream Libraries Reused

This formalization directly builds on canonical carriers and theorems from:
- **`Cslib` & `CslibFrontier`**: `Cslib.Crypto.{PseudorandomFunctionOver, PseudorandomFunction, PseudorandomGenerator, ComputationallyIndistinguishable, OneWay, CollisionResistant, HashFamily, TrapdoorFunction, prgFromPRF, indistinguishable_prgFromPRF, PseudorandomFunctionOver.toPRG, PseudorandomGenerator.oneWay, preimagePrefix_mem_NP, exists_inverse_of_preimagePrefix_mem_P, PRG.Generator.one_sub_card_div_le_advantage_rangeAdversary, PRF.isQueryBounded_queryPoints, Keccak.byteXof, Keccak.shake256Layout, Sponge.badEvent_of_hash_eq}`, `Cslib.Complexity.{P, NP, SAT, CookLevin.SAT_npComplete}`, `Cslib.Kolmogorov.{DescriptionMethod.universal, IsMartinLofRandom, ae_isMartinLofRandom, chaitinOmega, not_exists_computable_approx_chaitinOmega}`, `Cslib.RandomOracle.{answer, memoize, card_filter_lookup_isSome_le, memoize_cache_bounds, run_interpret_answer_complete_prob}`, and `Cslib.BitString.{coinFlips, uniformList, listXor, listRows, replaceRow}`.
- **`Mathlib`**: infinite product measures (`Measure.infinitePi`, `iIndepFun_infinitePi`), Lebesgue measure and Gaussian integrals (`integral_gaussian_Ioi`), computability (`Nat.Partrec`, `Computable`), periodic points (`Function.minimalPeriod`), and finite combinatorics.
