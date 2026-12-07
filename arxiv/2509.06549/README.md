# Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Timo Glaser, Alexander May, and Julian Nowakowski,
*Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys* (`arXiv:2509.06549v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys*
- **Author(s)**: Timo Glaser, Alexander May, Julian Nowakowski
- **Copyright**: Copyright © 2025 Timo Glaser, Alexander May, Julian Nowakowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06549 (`arXiv:2509.06549v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2509_06549.Entropy` | Rényi entropy `H_α`, limits (`α → 0⁺, 1, ∞`), strict monotonicity, product additivity, `KeyEnum` (`GetKey_D`), and Arikan's inequality (Lemma 2.2) |
| `Papers.arxiv_2509_06549.SteinSolution` | Mills' ratio bounds and exact Stein equation solution `f_z` / `h_z` with Lipschitz increment bounds |
| `Papers.arxiv_2509_06549.BerryEsseen` | Self-contained Stein's-method proof of the Berry–Esseen theorem (Lemma 2.3, explicit constant `20`) and its finite-`PMF` specialization |
| `Papers.arxiv_2509_06549.ClassicalGuessing` | Single-key and multi-key classical guessing (Defs 3.1, 3.3, 3.5; Algs 1–3; Thms 3.2, 3.4; Lemmas 3.6–3.7) |
| `Papers.arxiv_2509_06549.ExactGrover` | Exact Grover search (Lemma 2.4) and Montanaro's single-key upper & BBBV lower bounds (Theorem 4.1) on `Cslib.Quantum.State` |
| `Papers.arxiv_2509_06549.QuantumGuessing` | Cauchy–Schwarz baseline (`s ≥ 2`), Montanaro runtime (Thm 4.2), quantum speed-up (Thm 4.3), `QuantumMultiKeyGuess` (Alg 4), and Thm 4.4 |
| `Papers.arxiv_2509_06549.Distributions` | Section 5 analysis of all seven distributions (Bernoulli + Lemma 5.1 Small Noise LPN, Ternary, Discrete Gaussian, Binomial + Kyber bounds, Zipf, Geometric, Poisson) and joint non-vacuity witnesses |
| `Papers.arxiv_2509_06549` | Umbrella module re-exporting the full formalization |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2509_06549`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 2.1 (Rényi entropy, limits, monotonicity, product additivity) | `renyiEntropy`, `shannonEntropy`, `minEntropy`, `tendsto_renyiEntropy_zero`, `tendsto_renyiEntropy_one`, `tendsto_renyiEntropy_atTop`, `renyiEntropy_antitone`, `renyiEntropy_strictAnti_of_not_isUniformOnSupport`, `shannon_lt_renyi_two_thirds_lt_half_lt_log_card`, `shannonEntropy_iid`, `renyiEntropy_iid`, `minEntropy_iid` |
| Lemma 2.2 (`lemma:Arikan`, Arikan's inequality) | `KeyEnum`, `guessingMoment`, `arikan_inequality` |
| Lemma 2.3 (`lemma:BerryEsseen`, Berry–Esseen theorem) | `berry_esseen_pi`, `berry_esseen`, `berry_esseen_pmf` |
| Lemma 2.4 (`lemma:Grover`, Exact Grover search) | `phaseOracleWith`, `diffusionWith`, `exactGroverState`, `exactGroverQueries`, `exactGroverQueries_le`, `exactGrover_correct` |
| Definition 3.1 & Algorithm 1 (`alg:FullEnumSimple`, `KeyGuess`) | `keyOracle`, `keyGuess`, `keyGuessQueries`, `keyGuess_correct`, `classicalExpectedTime`, `classicalExpectedTime_eq_expected_queries` |
| Theorem 3.2 (`theo:arikan`, Arikan classical runtime) | `arikan_classical_runtime` |
| Definition 3.3 & Algorithms 2–3 (`alg:aborted`, `alg:multiGuess`) | `IsMultiKeySolution`, `topKeys`, `abortedKeyGuess`, `abortedKeyGuessQueries`, `multiKeyGuessRounds`, `multiKeyGuess`, `multiKeyGuessQueries`, `multiKeyGuessAmortizedCost`, `multiKeyGuess_isSolution` |
| Definition 3.5 (Core set & typical set) | `coreSet`, `typicalSet`, `typicalSet_subset_coreSet` |
| Lemma 3.6 (`lemma:typical`, core-set probability mass) | `coreSet_prob_ge_half_sub`, `exists_delta_coreSet_prob_ge` |
| Lemma 3.7 (`lemma:sizeCore`, core-set cardinality) | `card_coreSet_le`, `coreSet_subset_topKeys` |
| Theorem 3.4 (`theo:const`, classical multi-key runtime) | `multiKeyGuess_small_c`, `multiKeyGuess_large_c` |
| Theorem 4.1 (`theo:montanaro`, Montanaro Props. 2.1 & 2.4) | `montanaroBlockQueries`, `montanaro_upper_bound`, `runWithPhases`, `card_likely_le_of_runWithPhases`, `montanaro_lower_bound` |
| Cauchy–Schwarz quadratic speed-up baseline | `quantumExpectedTime`, `quantumSpeedup`, `quantumExpectedTime_le_sqrt_classicalExpectedTime`, `two_le_quantumSpeedup` |
| Theorem 4.2 (`theo:quantumArikan`, Montanaro runtime bounds) | `montanaro_runtime_bounds` |
| Theorem 4.3 (`theo:speedup`, quantum speed-up) | `quantum_speedup_lower_bound`, `quantum_speedup_product_lower_bound`, `quantum_speedup_superquadratic_eventually` |
| Algorithm 4 (`alg:qGuess`, `QuantumMultiKeyGuess`) | `quantumPrefixOracle`, `quantumPrefixState`, `quantumPrefixState_correct`, `quantumPrefixGuess`, `quantumMultiKeyGuessRounds`, `quantumMultiKeyGuess`, `quantumMultiKeyGuessQueries`, `quantumMultiKeyGuessAmortizedCost`, `quantumMultiKeyGuess_isSolution` |
| Theorem 4.4 (`theo:qConst`, quantum multi-key runtime) | `quantumMultiKeyGuess_small_c`, `quantumMultiKeyGuess_large_c` |
| Section 5 Bernoulli & Lemma 5.1 (Small Noise LPN) | `bernoulliPMF`, `isUniformOnSupport_bernoulli_iff`, `bernoulli_superquadratic`, `small_noise_lpn_entropy_ratio`, `small_noise_lpn_speedup_omega`, `bernoulli_point_one_speedup_gt` |
| Section 5 Ternary `T(p)` | `ternaryPMF`, `isUniformOnSupport_ternary_iff`, `ternary_superquadratic`, `ternary_speedup_unbounded` |
| Section 5 Discrete Gaussian `D_{S, σ}` | `discreteGaussianPMF`, `discreteGaussian_superquadratic`, `discreteGaussian_tendsto_two_atTop`, `discreteGaussian_unbounded_at_zero` |
| Section 5 Binomial `Bin(m, 1/2)` & Kyber bounds | `binomialHalfPMF`, `binomialHalf_superquadratic`, `binomial_four_speedup_gt`, `binomial_six_speedup_gt` |
| Section 5 Zipf `Z(N, t)` | `zipfPMF`, `zipf_superquadratic` |
| Section 5 Geometric `Geo(N, p)` | `truncGeometricPMF`, `truncGeometric_superquadratic`, `truncGeometric_speedup_unbounded` |
| Section 5 Poisson `Poi(N, λ)` | `truncPoissonPMF`, `truncPoisson_superquadratic`, `truncPoisson_speedup_unbounded` |

## Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than duplicating
definitions:

- **`CslibFrontier.Probability.*`**: `Cslib.Probability.PMF.entropy`, `surprisal`, `minEntropy`,
  `iid`, `entropy_pi`, `pi_sum_ge_mean_add`, `pi_sum_le_mean_sub_card_mul`, and `toOuterMeasure`
  event helpers.
- **`CslibFrontier.Computability.QueryComplexity.Quantum.*`**: `Cslib.Quantum.State`,
  `phaseOracle`, `run`, `regProb`, `ctrlProj`, `marked`, `uniform`, `grover`, `groverAngle`,
  `run_grover`, and `regProb_run_grover`.
- **`TauCeti.Probability.Distributions.Gaussian.Cdf`**: `cdf_gaussianReal_eq`,
  `cdf_gaussianReal_eq_cdf_zero_one`, `cdf_gaussianReal_zero_one_neg`, `cdf_gaussianReal_self`,
  `strictMono_cdf_gaussianReal`, `hasDerivAt_cdf_gaussianReal`, and `integral_Iic_gaussianPDFReal`.
- **`Mathlib`**: `PMF`, `Measure.pi`, `ProbabilityTheory.iIndepFun`, `IdentDistrib`,
  `ProbabilityTheory.cdf`, `gaussianReal`, `Real.inner_le_Lp_mul_Lq`, `ConvexOn`, and
  `Tuple.sort`.
