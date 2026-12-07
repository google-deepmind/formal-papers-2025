# Random Number Generation from Pulsars

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hayder Tirmazi, *"Random Number Generation from Pulsars"*
([`arXiv:2502.18430v2`](https://arxiv.org/abs/2502.18430), `cs.CR`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Random Number Generation from Pulsars*
- **Author(s)**: Hayder Tirmazi
- **Copyright**: Copyright © 2025 Hayder Tirmazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18430 (`arXiv:2502.18430v2`); arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Main Results

Every formalizable mathematical definition, assumption, theorem, and proof in Appendix A (*Formal
Definitions & Proofs*) of `arXiv:2502.18430v2`, together with the binary per-bit min-entropy bound
in Section 3 (*Evaluation*) and an explicit $8$-bit $\mathrm{GF}(2^8)$ universal-hashing
instantiation, is formalized in `namespace Papers.arxiv_2502_18430` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms:

- **Statistical Distance, $\varepsilon$-Closeness, Min-Entropy, and $k$-Sources
  (Appendix A, Definitions 1–4; `Papers/arxiv_2502_18430/Defs.lean`)**: Measure-theoretic
  definitions `rvStatisticalDistance`, `IsEpsClose`, `rvMinEntropy`, `rvMinEntropyPerBit` (with
  `rvMinEntropyPerBit_mem_Icc` proving the `[0, 1]` bits-per-bit range on `{0, 1}^n` from
  Section 3), and `IsKSourceRV` over arbitrary probability spaces `(Ω, P)` and finite universes
  `U`, proved equal to the explicit point-mass sums and maxima of Appendix A.
- **Pulsar Timing Entropy Assumption (Appendix A, Assumption 1; `IsPulsarTimingSource`)**:
  Formalizes Assumption 1 as an explicit hypothesis predicate asserting that the pulsar
  timing-variation random variable $P_X$ is a $k$-source with non-trivial min-entropy $k > 0$,
  together with `IsPulsarTimingSource.two_le_card` ($|U| \ge 2$) and
  `IsPulsarTimingSource.not_ae_eq_const`.
- **Strong Randomness Extractors and Universal Hash Families (Appendix A, Definitions 5–6;
  `IsRandomnessExtractor`, `IsBitstringUniversalHash`)**: Formalizes the independent-random-variable
  definition of a $(k, \varepsilon)$-extractor on $\{0, 1\}^n \times \{0, 1\}^d \to \{0, 1\}^m$
  (universe polymorphic in the sample space $\Omega$) and proves its two-way equivalence
  `isRandomnessExtractor_iff_isStrongSeededExtractor` with `InformationTheory.IsStrongSeededExtractor`,
  alongside dyadic universal hash families of cardinality $2^d$ with collision probability
  $\le 2^{-m}$.
- **Leftover Hash Lemma (Appendix A, Theorem 1; `leftover_hash_lemma`,
  `leftover_hash_lemma_bitstring`, `leftover_hash_lemma_rv`)**: Proves from first principles (via
  collision probability and Cauchy–Schwarz in
  `PaperLib.InformationTheory.RandomnessExtractor.LeftoverHash`) that for any universal hash family
  $\mathcal{H}$ of size $2^d$ with output length $m = k - 2\log_2(1/\varepsilon)$ ($\varepsilon > 0$),
  hash evaluation $(x, h) \mapsto h(x)$ is a strong $(k, \varepsilon / 2)$-extractor.
- **Pulsar RNG Main Theorem (Appendix A, Theorem 2; `pulsarRNG_isStrongSeededExtractor`,
  `pulsarRNG_isRandomnessExtractor`, `pulsarRNG_timing_source_epsClose`,
  `pulsarRNG_achievable_of_pulsarTimingSource`)**: Proves that the Pulsar RNG
  $\mathcal{E}_p(p_x, h) = h(p_x)$ is a strong $(m + 2\log_2(1/\varepsilon), \varepsilon / 2)$-extractor
  (and hence also a strong $(m + 2\log_2(1/\varepsilon), \varepsilon)$-extractor), and combines
  Assumption 1 (`IsPulsarTimingSource`) with Theorem 1 (the Leftover Hash Lemma) to bound the
  statistical distance of $(\mathcal{E}_p(P_X, h_p), h_p)$ from ideal uniform randomness
  $(U_m, h_p)$.
- **Concrete $8$-Bit $\mathrm{GF}(2^8)$ Joint Witness
  (`exists_nondegenerate_pulsarRNG_8bit_witness`)**: Instantiates all hypotheses simultaneously on a
  genuinely biased $8$-bit source ($H_\infty = 6$ bits, per-bit min-entropy $3/4 \in (0, 1)$) and
  an explicit $256$-element $\mathrm{GF}(2^8)$ universal hash family into $\{0, 1\}^2$, achieving
  statistical distance $\le 1/8$ from uniform.

*Empirical scope note*: Observational NANOGrav and EPTA timing-residual datasets, empirical Shannon
and min-entropy measurements (Figures 1–4 and Table 1), concrete SHA-512 / SHAKE-256 hash
instantiations, and NIST SP800-22b statistical test outputs (Table 2) in Sections 2–3 are empirical
evaluations outside the scope of mathematical theorems.

## Formalization Notes

- **Theorem 2 (Appendix A) parameter conventions**: The statement of Theorem 2 in Appendix A writes
  that $\mathcal{E}_p$ is a strong $(m + 2\log_2(1/\varepsilon))$-extractor with seed length $d$ and
  output length $m$, using shorthand that omits the second extractor parameter $\varepsilon / 2$
  inherited from Theorem 1 (the Leftover Hash Lemma), and leaves implicit the universal hash family
  hypothesis on $\mathcal{H}$ and the entropy threshold $m + 2\log_2(1/\varepsilon) \le k$. In the
  formalization, `pulsarRNG_isStrongSeededExtractor` and `pulsarRNG_isRandomnessExtractor` make
  these hypotheses explicit and prove the strong
  $(m + 2\log_2(1/\varepsilon), \varepsilon / 2)$-extractor guarantee (with
  `pulsarRNG_isStrongSeededExtractor_eps` recording the $\varepsilon$ corollary), while
  `pulsarRNG_timing_source_epsClose` and `pulsarRNG_achievable_of_pulsarTimingSource` connect this
  directly to Assumption 1 (`IsPulsarTimingSource`).

## Module Map

| Source section (`sn-article.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 3 (line 240) & Appendix A, Definitions 1–6 and Assumption 1 (lines 365–410) | `Papers/arxiv_2502_18430/Defs.lean` | `BitString`, `gf2EquivBitString`, `rvStatisticalDistance`, `IsEpsClose`, `rvMinEntropy`, `rvMinEntropyPerBit`, `IsKSourceRV`, `IsPulsarTimingSource`, `IsRandomnessExtractor`, `IsBitstringUniversalHash` |
| Appendix A, Pulsar RNG construction, Theorem 1 (Leftover Hash Lemma), and Theorem 2 (Pulsar RNG Main Theorem) (lines 412–435) | `Papers/arxiv_2502_18430/PulsarRNG.lean` | `pulsarRNGFinset`, `pulsarRNGSeeded`, `leftover_hash_lemma`, `leftover_hash_lemma_bitstring`, `leftover_hash_lemma_rv`, `pulsarRNG_isStrongSeededExtractor`, `pulsarRNG_isRandomnessExtractor`, `pulsarRNG_timing_source_epsClose`, `pulsarRNG_achievable_of_pulsarTimingSource`, `exists_nondegenerate_pulsarRNG_8bit_witness` |
| Umbrella export | `Papers/arxiv_2502_18430.lean` | Re-exports `Defs` and `PulsarRNG` |
