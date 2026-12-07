# Black-Box Crypto is Useless for Pseudorandom Codes (`arXiv:2506.01854`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Black-Box Crypto is Useless for Pseudorandom Codes* by Sanjam Garg, Sam Gunn, and Mingyuan Wang (`arXiv:2506.01854`).

All formalized results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Black-Box Crypto is Useless for Pseudorandom Codes*
- **Author(s)**: Sanjam Garg, Sam Gunn, Mingyuan Wang
- **Copyright**: Copyright © 2025 Sanjam Garg, Sam Gunn, Mingyuan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.01854 (`arXiv:2506.01854v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2506_01854` across the six modules under `Papers/arxiv_2506_01854/`:

- `Papers/arxiv_2506_01854/InformationTheory.lean` — Binary-logarithm Pinsker inequality (`two_mul_dist_sq_le_logb_card_sub_entropy`), Fact 1 (`fact_pinsker_app`), conditional entropy subadditivity (`conditionalEntropy_fin_le_sum`), generalized multi-sample-to-single-sample keyed pseudorandomness (`dist_key_sample_uniform_le`, `dist_key_sample_uniform_le_of_forall`), and Lemma 1 (`lemma_stats`).
- `Papers/arxiv_2506_01854/Hypercontractivity.lean` — Binary symmetric channel bridge (`bscChannel`, `bscChannel_expect_eq_noiseOp`, `uniform_bind_bscChannel`), Theorem 1 (`theorem_hypercontractivity`, instantiated directly from `Cslib.BitString.lpNorm_two_noiseOp_le`), and Lemma 2 (`lemma_main`).
- `Papers/arxiv_2506_01854/Defs.lean` — Private-key PRCs (Definition 1, `PrivateKeyPRC`), standard and local-state zero-bit binary PRCs (`StandardZeroBitPRC`, `LocalStateZeroBitPRC`), random-oracle PRCs (`QueryFreeKeyGenROPRC`, `ROZeroBitPRC`, `ROZeroBitPRCFamily`, `IsStatisticallySecureROPRC`), black-box crypto oracles (Definition 2, `CryptoOracle`, via `Cslib.Probability.IsOraclePPTOn`), and crypto+auxiliary oracle PRC families (`CryptoAuxOraclePRCFamily`, `IsStatisticallySecureCryptoAuxPRC`).
- `Papers/arxiv_2506_01854/CompilerBase.lean` — Bitstring key/cache packing (`packKey`, `unpackKey`, `compiledKeyLen`), lazy/eager random-oracle transcript simulation (`eagerWithQueries`, `lazyWithQueries`, `runTranscript`), Figure 1 compiler (`compiledPRC`), exact preservation of multi-sample pseudorandomness (`compiledPRC_multiEncDist_eq`) and soundness (`compiledPRC_soundnessProb_eq`), `IdenticalUntilBad` coupling (`dec_lazy_diff_le`), and the heavy-query `Bad₁` bound (`bad1_prob_le`).
- `Papers/arxiv_2506_01854/Compiler.lean` — Light-query `Bad₂` bound (`bad2_prob_le`) via Lemma 2, Figure 1 completeness difference bound (`compiledPRC_completeness_diff_le`), Lemma 3 (`lemma_ro_1_finite`, `lemma_ro_1`), and the concrete stateless per-call resampling counterexample (`stateless_compiler_sd_can_increase`).
- `Papers/arxiv_2506_01854/Impossibility.lean` — `KeyGen` query removal (`removeKeyGenQueries`), standard-model completeness–soundness tradeoff (`standard_prc_completeness_soundness_gap`), Theorem 3 (`theorem_ro_main_finite`, `theorem_ro_main`), Informal Theorem 1 (`impossibility_random_oracle`), Corollary 4 (`corollary_crypto_oracle_impossibility`), Informal Corollaries 2–3 (`corollary_crypto_oracle_only`, `corollary_crypto_pspace_impossibility` using `Cslib.Complexity.TQBF_pspaceComplete`), and joint non-vacuity witnesses (`witnessPrivateKeyPRC`, `witnessROZeroBitPRC`, `witnessROZeroBitPRC_valid`, `witnessCryptoOracle`, `witnessCryptoAuxPRCFamily`).

## Coverage of Paper Results

| Source Item (`arXiv:2506.01854`) | Lean Declaration(s) (`Papers.arxiv_2506_01854.*`) | Notes |
| :--- | :--- | :--- |
| Informal Theorem 1 (`01-intro.tex:37-40`) | `impossibility_random_oracle` | Impossibility of statistically secure ROM PRCs under any constant-rate `N_ρ`. |
| Informal Corollary 2 (`01-intro.tex:54-56`) | `corollary_crypto_oracle_only` | Specializes Corollary 4 to pure crypto oracle (`A = ∅`). |
| Informal Corollary 3 (`01-intro.tex:64-66`) | `corollary_crypto_pspace_impossibility` | Specializes Corollary 4 to crypto oracle + `PSPACE`-complete `TQBF` (`Cslib.Complexity.TQBF_pspaceComplete`). |
| Fact 1 (`fact:pinsker-app`, `03-prelims.tex:19-25`) | `fact_pinsker_app` | Proved on `[0, 1/4]` via Pinsker + Winter's coupling (see Formalization Notes). |
| Lemma 1 (`lem:stats`, `03-prelims.tex:38-47`) | `lemma_stats`, `dist_key_sample_uniform_le`, `dist_key_sample_uniform_le_of_forall` | Uniform-key statement + generalized arbitrary-key / non-independent-sample bound. |
| Definition 1 (`def:prc`, `03-prelims.tex:84-111`) | `PrivateKeyPRC`, `StandardZeroBitPRC`, `PrivateKeyPRC.toStandardZeroBit` | Full private-key PRC over arbitrary finite alphabet + reduction to zero-bit binary PRCs. |
| Theorem 1 (`theorem:hypercontractivity`, `03-prelims.tex:154-159`) | `theorem_hypercontractivity` | Direct instantiation of `Cslib.BitString.lpNorm_two_noiseOp_le`. |
| Lemma 2 (`lem:main`, `03-prelims.tex:164-171`) | `lemma_main` | Arbitrary randomized `f, g : BitString n → PMF Y` via Cauchy–Schwarz + 3-term weighted AM–GM. |
| Definition 2 (`03-prelims.tex:218-220`) | `CryptoOracle` | Stateless PPT oracle machine `B^R` backed by `Cslib.Probability.IsOraclePPTOn`. |
| Theorem 2 (`[LMW25]`, `03-prelims.tex:225-231`) | *(informal motivating background)* | Paraphrase of external `[LMW25]` constructions; unused in Section 4 (see Formalization Notes). |
| Figure 1 (`fig:compiler`, `fig-compiler.tex:1-24`) & Lemma 3 (`lem:ro-1`, `04-prc-ro.tex:14-25`) | `compiledPRC`, `lemma_ro_1_finite`, `lemma_ro_1`, `stateless_compiler_sd_can_increase` | Proved with encoder-local state `F₁` (`LocalStateZeroBitPRC`); finite-`m` and unbounded-`m` forms plus stateless resampling counterexample (see Formalization Notes). |
| Theorem 3 (`thm:ro-main`, `04-prc-ro.tex:162-170`) | `theorem_ro_main_finite`, `theorem_ro_main` | Standard stateless ROM PRC completeness–soundness bound (finite-`m` and `ℓ''/m`-free forms; see Formalization Notes). |
| Corollary 4 (`04-prc-ro.tex:187-189`) | `corollary_crypto_oracle_impossibility` | Impossibility relative to any crypto oracle `B` and arbitrary deterministic oracle `A`. |

## Formalization Notes

1. **Encoder-local state vs. per-call resampling in Figure 1 / Lemma 3 (`fig-compiler.tex:16`, `04-prc-ro.tex:14-43`, `arXiv:2506.01854`)**:
   In Figure 1, the compiled encoder `Enc'(sk')` samples a random completion `F₁` consistent with the cached query-answer list stored in `sk'` and runs `Enc^{F₁}(sk)`. If `Enc'` resamples a fresh independent completion `F₁` on every encoding call (stateless encoding), then the `m`-sample codeword distribution need not preserve the `m`-sample statistical distance `ε` of the original random-oracle PRC. Specifically, `Papers.arxiv_2506_01854.stateless_compiler_sd_can_increase` proves under standard Lean axioms on the concrete 2-bit query-free-`KeyGen` scheme `statelessCounterexamplePRC` (whose decoder makes zero oracle queries and whose encoder queries `R` once) that for `m = 2` the original scheme has statistical distance `9/16` from uniform on `({0,1}^2)^2`, whereas stateless per-call resampling of `F₁` strictly increases the 2-sample statistical distance to `5/8 > 9/16`.
   Holding the sampled completion `F₁` as encoder-local state initialized once per key (`LocalStateZeroBitPRC`, with the shared secret key length unchanged at `ℓ' = ℓ + ⌈λ/τ⌉ Q (qLen + 2)`) makes the `m`-sample encoding distribution (`compiledPRC_multiEncDist_eq`) and soundness probability (`compiledPRC_soundnessProb_eq`) identical to those of the original scheme, so all four conclusions of Lemma 3 hold verbatim (`lemma_ro_1_finite`, `lemma_ro_1`). Furthermore, the main impossibility results — Theorem 3 (`theorem_ro_main_finite`, `theorem_ro_main`), Informal Theorem 1 (`impossibility_random_oracle`), and Corollary 4 (`corollary_crypto_oracle_impossibility`) — apply unconditionally to standard stateless random-oracle and crypto-oracle PRCs, because the completeness–soundness tradeoff (`standard_prc_completeness_soundness_gap`) only invokes single-sample encoding together with `dist_key_sample_uniform_le` (which does not require conditional independence across the `m` samples given the shared key).

2. **Proof route for Fact 1 (`fact:pinsker-app`, `03-prelims.tex:19-32`, `arXiv:2506.01854`)**:
   The statement of Fact 1 holds verbatim for all `ε = SD(X, R) ≤ 1/4` (`fact_pinsker_app`). The Lean proof establishes the upper bound directly via Winter's coupling continuity bound (`H(R) - H(X) ≤ ε log₂ |S| + (1 + ε) h₂(ε / (1 + ε))`) together with the elementary inequality `(1 + ε) h₂(ε / (1 + ε)) ≤ 2 √ε` on `[0, 1/4]`, avoiding the intermediate inequality `2 ε log₂(1/ε) ≤ 2 √ε` written in `03-prelims.tex:31` (which does not hold near `ε = 1/4`).

3. **Randomized functions in Lemma 2 (`lem:main`, `03-prelims.tex:164-212`, `arXiv:2506.01854`)**:
   The statement of Lemma 2 holds verbatim for arbitrary randomized functions `f, g : {0,1}^n → PMF Y` (`lemma_main`). The Lean proof applies Cauchy–Schwarz and hypercontractivity directly to the output-probability functions `p_y(x) = Pr[f(x) = y]` and `q_y(x) = Pr[g(x) = y]` and closes the sum over `y ∈ Y` via 3-term weighted AM–GM, without needing a reduction to deterministic `g`.

4. **Informal background Theorem 2 (`03-prelims.tex:225-231`, `arXiv:2506.01854`)**:
   Section 3.5 includes an informal paraphrase of a result of Lin, Mook, and Wichs (`[LMW25]`, EUROCRYPT 2025) stating that there exist crypto oracles implementing VBB obfuscation for Turing machines and the generic multilinear group. Neither primitive is defined in `arXiv:2506.01854` and Theorem 2 is not used in any proof in Section 4, so it is omitted rather than approximated by surrogate definitions.

5. **Finite-`m` vs. `ℓ'/m`-free forms of Lemma 3 and Theorem 3 (`03-prelims.tex:48`, `04-prc-ro.tex:14-25, 162-185`, `arXiv:2506.01854`)**:
   In `04-prc-ro.tex:20` and `04-prc-ro.tex:168`, Lemma 3 and Theorem 3 drop the `√ε / m` and `ℓ' / m` terms from Lemma 1 (`lem:stats`) when writing `O(Q² √(ε n))`. For a fixed finite scheme `C` (or even asymptotically when `ε(λ)` is negligible and `m(λ)` is polynomial), the `ℓ' / m` term cannot be absorbed into `O(√(ε n))`—a point also noted in the source manuscript's comment at `03-prelims.tex:48` (*"For the tight bound, we will need to set `m` to be super-polynomial"*). Accordingly, the formalization provides two complementary forms:
   - The **finite-`m` quantitative statements** `lemma_ro_1_finite` and `theorem_ro_main_finite`, which retain the exact `2 √ε / m + ℓ' / m` and `2^{-λ} Q / τ` terms for any single sample count `m > 0` without strengthening the pseudorandomness hypothesis.
   - The **`ℓ'/m`-free wrappers** `lemma_ro_1` and `theorem_ro_main`, which match the paper's `Q² √(2 ε n)` / `(Q² + 1) √(2 ε n)` bounds by assuming unbounded-sample pseudorandomness (`∀ m > 0, dist (C.multiEncDist m) ... ≤ ε`) for the fixed scheme `C` (and, in `theorem_ro_main`, eliminating `2^{-λ'} Q / τ` by letting `λ' → ∞`).
   All main asymptotic impossibility theorems (`impossibility_random_oracle`, `corollary_crypto_oracle_impossibility`, `corollary_crypto_oracle_only`, and `corollary_crypto_pspace_impossibility`) invoke only the finite-`m` bound `theorem_ro_main_finite` at a genuinely **polynomially bounded** sample count `m(λ) = (λ + 1)^degM`, matching PPT statistical pseudorandomness (`IsStatisticallySecureROPRC`, `IsStatisticallySecureCryptoAuxPRC`).
