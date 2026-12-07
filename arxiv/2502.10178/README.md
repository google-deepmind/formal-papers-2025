# Formalization of `arXiv:2502.10178v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Marco Bondaschi, Nived Rajaraman, Xiuying Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan Makkuva,
> *From Markov to Laplace: How Mamba In-Context Learns Markov Chains*,
> `arXiv:2502.10178v2` (2026).

All formalized definitions, theorems, disproofs, and repairs live inside `namespace Papers.arxiv_2502_10178` and compile with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *From Markov to Laplace: How Mamba In-Context Learns Markov Chains*
- **Author(s)**: Marco Bondaschi, Nived Rajaraman, Xiuying Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan Makkuva
- **Copyright**: Copyright © 2026 Marco Bondaschi, Nived Rajaraman, Xiuying Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan Makkuva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10178 (`arXiv:2502.10178v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Order-`k` binary and general `Fin S` Markov chains are modeled via `TauCeti.Probability.markovChainLaw`, Dirichlet priors via `TauCeti.Probability.dirichletMeasure`, Beta marginals via `TauCeti.Probability.betaMeasure`, uniform distributions on `[0, 1]` via `TauCeti.Probability.uniformMeasure`, Bernoulli distributions via `InformationTheory.bernoulliPMF`, neural activations and softmax via `NeuralNetwork.relu`, `Real.log (1 + Real.exp ·)`, and `InformationTheory.softmax`, Shannon/cross-entropy via `InformationTheory.pmfCrossEntropy` and `InformationTheory.shannonEntropyRVReal`, and KL divergence via `InformationTheory.discreteKLDiv` and `InformationTheory.binaryKLDiv`.
- **Non-theorem empirical sections**: Empirical training experiments, plots, hyperparameter tables (`empirical.tex`, `beyond.tex` Table 1, `appendix.tex` Tables 2–9), and speculative remarks (the KL-divergence remark at the end of `appendix.tex:496` and future higher-order extensions at `theory.tex:110`) are outside theorem-proving scope; the finite-alphabet `S ≥ 2` and `Dir(β)` (`β > 0`) extensions of `thm:lower-bound` in `appendix.tex:496` are formalized in `VocabLowerBound.lean` and `VocabLowerBoundWitness.lean`, and `figures/mamba.tex` matches `eq:embedding`–`eq:prediction`.

## Formalization Notes

1. **Almost-sure quantifier in `thm:lower-bound` (`theory.tex:91-94`, `appendix.tex:422-434, 496`, `arXiv:2502.10178v2`)**:
   - *Source statement*: `theory.tex:91-94` (Theorem 2, for time-varying maps `(h_t, g_t)`) assumes that for any sufficiently large `t`, almost surely over `P ~ Dir(1)` and `x_1^t ~ P`, `‖ℙ_θ(· | x_1^t) - ℙ_1^(k)(· | x_1^t)‖_∞ ≤ ε`. Similarly, `appendix.tex:422-425` requires pointwise closeness almost surely (and `appendix.tex:496` extends this to finite alphabets `S ≥ 2` and `Dir(β)` priors for `β > 0`).
   - *Mathematical divergence*: By the pigeonhole principle on any finite state space `State`, at sufficiently large horizon `t₁` two distinct all-zero prefix lengths collide in hidden state (`H_{t₁}(y₀) = H_{t₁}(y₁)`). Appending a shared deterministic suffix produces two length-`t` sequences `x₀, x₁` with identical recurrent hidden state (hence identical prediction `g_t(H_t)`) whose add-`β` Laplacian probabilities differ by more than `2ε` for any `ε ∈ (0, 1/2)`. Because every interior Markov kernel `P` (`P(u, j) > 0` for all contexts `u` and symbols `j`) assigns positive probability to both `x₀` and `x₁`, no finite-state recurrent model—even time-varying—can satisfy the almost-sure pointwise error bound for even a single interior `P`.
   - *Formal disproofs*:
     - `Papers.arxiv_2502_10178.finiteStateRecurrent_not_all_close_of_Ioo` (`LowerBoundLemma.lean`): exhibits `t ≥ max T₀ k` at which every interior kernel `P` assigns strictly positive `markovSeqPMF` probability to error `> ε`.
     - `Papers.arxiv_2502_10178.finiteStateRecurrent_not_ae_close` (`LowerBoundLemma.lean`) and `Papers.arxiv_2502_10178.vocabFiniteStateRecurrent_not_ae_close` (`VocabLowerBound.lean`): deduce strictly positive error probability for `dirichletKernelPrior k 1`-almost every `P` (and `vocabDirichletKernelPriorK S k β`-almost every `P` for `S ≥ 2, β > 0`).
     - `Papers.arxiv_2502_10178.finiteStateRecurrent_not_literal_ae`, `Papers.arxiv_2502_10178.finiteStateRecurrent_ae_not_eventually_ae`, `Papers.arxiv_2502_10178.finiteStateRecurrent_dist_not_literal_ae`, `Papers.arxiv_2502_10178.finiteStateRecurrent_joint_error_pos` (`RecurrentLowerBoundExtras.lean`), and `Papers.arxiv_2502_10178.vocabFiniteStateRecurrent_not_literal_ae` (`VocabLowerBound.lean`): directly refute both quantifier orders of the literal `a.s.` pointwise guarantee (binary scalar, full `Bool → ℝ`, and `Fin S → ℝ` `ℓ_∞`-norm) and establish strictly positive prior-expected error probability at arbitrarily large horizons.
   - *Sharp repair and non-vacuity witnesses*:
     - `FiniteStateRecurrentHighProbConvergence` (`LowerBound.lean`), `FiniteStateRecurrentDistHighProbConvergence` (`RecurrentLowerBoundExtras.lean`), and `VocabFiniteStateRecurrentHighProbConvergence` (`VocabConcentration.lean`) replace the unsatisfiable almost-sure condition with joint high-probability convergence over `(P, x_1^t)` (for every `δ > 0`, the joint failure probability is at most `δ` for all large `t`).
     - `recurrent_card_state_lower_bound` and `recurrent_lower_bound_high_prob` (`LowerBound.lean`), `recurrent_lower_bound_bit_vec`, `recurrent_lower_bound_dist_high_prob`, and `recurrent_lower_bound_dist_bit_vec` (`RecurrentLowerBoundExtras.lean`), and `vocab_recurrent_card_state_lower_bound`, `vocab_recurrent_lower_bound_high_prob`, `vocab_recurrent_lower_bound_omega`, `vocab_recurrent_lower_bound_log_eps`, and `vocab_recurrent_lower_bound_bit_vec` (`VocabLowerBound.lean`) prove `|State| ≥ (1 / (2ε))^(2^k)` and `d * p ≥ 2^k * (1 - 3ε) * Real.log (1 / ε)` (binary) as well as `d * p ≥ Ω(S^k)` for all `S ≥ 2` and `Dir(β)` (`β > 0`).
     - `exists_high_prob_finiteStateRecurrent_witness` (`LowerBoundWitness.lean`), `exists_high_prob_finiteStateRecurrent_dist_witness`, `exists_nonvacuous_recurrent_lower_bound_hypotheses`, `exists_nonvacuous_recurrent_dist_lower_bound_hypotheses` (`RecurrentLowerBoundExtras.lean`), `exists_high_prob_vocabFiniteStateRecurrent_witness`, and `exists_nonvacuous_vocab_recurrent_lower_bound_hypotheses` (`VocabLowerBoundWitness.lean`) construct explicit finite-state time-varying recurrent machines satisfying high-probability convergence and all lower-bound hypotheses for every `S ≥ 2`, `k ≥ 1`, `β > 0`, and `ε > 0`, proving joint non-vacuity.

2. **Time-invariant vs. time-varying recurrent maps (`theory.tex:88-89`, `appendix.tex:410-413`, `arXiv:2502.10178v2`)**:
   - *Source statement*: `theory.tex:88-89` models `H_t = h_t(H_{t-1}, x_t)` and `y_t = g_t(H_t)` with time-varying maps `(h_t, g_t)`, whereas `appendix.tex:410-413` drops the `_t` subscript and writes `H_t = h(H_{t-1}, x_t)` and `y_t = g(H_t)`.
   - *Mathematical divergence and resolution*: For any finite state space `State` and time-invariant `(h, g)`, `(lastContext, runRecurrent)` forms a finite-state time-homogeneous Markov chain whose positive-probability reachability graph is independent of interior kernels `P`. Any reachable sink component contains a vertex `(u*, s*)` whose constant output `g(s*)` cannot simultaneously stay within `ε < 1/2` of separated Dirichlet-positive boxes around `P(· | u*)`, preventing joint high-probability convergence for all `ε ∈ (0, 1/2)`.
   - *Formal disproofs*: `Papers.arxiv_2502_10178.finiteStateRecurrent_timeInvariant_not_highProb`, `Papers.arxiv_2502_10178.finiteStateRecurrent_dist_timeInvariant_not_highProb` (`RecurrentLowerBoundExtras.lean`), and `Papers.arxiv_2502_10178.vocabFiniteStateRecurrent_timeInvariant_not_highProb` (`VocabLowerBound.lean`) prove that high-probability convergence fails for every finite-state time-invariant `(h, g)` when `0 < ε < 1/2` (while for `1/2 ≤ ε < 1` the lower-bound right-hand side is negative). Consequently, the main lower bounds retain `theory.tex:88-89`'s time-varying `(h_t, g_t)`, under which the hypotheses are jointly non-vacuous.

3. **Bucket-shift radius `r = ⌈η / ε⌉` (`appendix.tex:476`, `arXiv:2502.10178v2`)**:
   - *Source statement*: `appendix.tex:476` states that `|pHat - p| ≤ ε + η` implies `|round(pHat) - round(p)| ≤ ⌈η / ε⌉`.
   - *Mathematical divergence and repair*: Even when `η = 0`, a perturbation of size `ε` can cross a bucket boundary (`ε = 1/4`, `η = 0`, `p = 1/4`, `pHat = 1/8` gives `|round(pHat) - round(p)| = 1 > 0`). Formalized via counterexample `Papers.arxiv_2502_10178.roundBucket_shift_counterexample` and sharp repair `Papers.arxiv_2502_10178.roundBucket_shift_le` (`|roundBucket ε pHat - roundBucket ε p| ≤ 1 + ⌈η / ε⌉`, `LowerBoundLemma.lean`). With `r = 1` at `η → 0`, applying `lemma1_shannon_entropy_bucket_lower_bound` alone incurs an extra `- Real.log 3` term (`appendix.tex:478, 486`); `recurrent_card_state_lower_bound` (`LowerBound.lean`) instead uses a direct `ℓ_∞`-cube covering bound to recover the exact unshifted lower bound `d * p ≥ 2^k * (1 - 3ε) * Real.log (1 / ε)` (via `Real.log (1 / (2ε)) / Real.log 2 ≥ (1 - 3ε) * Real.log (1 / ε)` on `(0, 1/3)`).

4. **Boundary bucket probability sum (`appendix.tex:454-460`, `arXiv:2502.10178v2`)**:
   - *Source statement*: `appendix.tex:454-460` evaluates `Pr(round(P(0 | z_1^k)) = j)` as `ε` for `1 ≤ j ≤ |B_ε| - 2` and `3ε / 2` for `j = 0` and `j = |B_ε| - 1`.
   - *Mathematical divergence and repair*: For `|B_ε| = 1 / ε ≥ 2`, those weights sum to `(|B_ε| - 2) * ε + 2 * (3ε / 2) = 1 + ε > 1`, proved in `Papers.arxiv_2502_10178.bucket_probs_sum_gt_one` (`LowerBoundLemma.lean`). Lemma 1 (`lemma1_shannon_entropy_bucket_lower_bound`) remains true as stated because `roundBucket` partitions `[0, 1]` into buckets each of Lebesgue measure at most `ε` (`uniformMeasure_roundBucketFin_le`), without relying on `appendix.tex:454-460`.

5. **Natural logarithm convention (`background.tex:5`, `theory.tex:97`, `appendix.tex:400-401`)**:
   - Throughout the paper, `log` denotes the natural logarithm (`Real.log`), matching the inequality `log(1 + ε) ≤ ε` at `appendix.tex:400-401`. In `thm:lower-bound` (`theory.tex:97`), `Fintype.card S ≤ 2^(d * p)` yields `d * p ≥ Real.log (1 / (2ε)) / Real.log 2 · 2^k ≥ 2^k (1 - 3ε) Real.log (1 / ε)` directly in natural logarithms.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_10178/MarkovDefs.lean` | Order-`k` binary Markov chain law, Dirichlet prior, counts, Laplacian estimator |
| `Papers/arxiv_2502_10178/Defs.lean` | Full `Mamba` & `MambaZero` binary models, `confusableSeq0`/`1` |
| `Papers/arxiv_2502_10178/VocabMambaDefs.lean` | General `Fin S` counts, `vocabLaplacianProb`, `MambaVocab`/`MambaZeroVocab`, `Bool ↔ Fin 2` bridge |
| `Papers/arxiv_2502_10178/LaplacianBridge.lean` | Infinite-path bridge (`orderKChainLaw_map_extractPrefix`) & sequence marginals |
| `Papers/arxiv_2502_10178/LaplacianOptimality.lean` | Beta-Dirichlet posterior, KL excess loss, binary cross-entropy optimality (`app:laplace`) |
| `Papers/arxiv_2502_10178/VocabLaplacianOptimality.lean` | General `Fin S` (`k = 1`, uniform `ν`) Dirichlet posterior & cross-entropy optimality (`eq:loss`, `app:laplace`) |
| `Papers/arxiv_2502_10178/MambaWarmup.lean` | `sec:warmup` `w = 1` impossibility, `aParam = 0` sharpness, balance lemma |
| `Papers/arxiv_2502_10178/MambaOrderOne.lean` | Explicit `d = N = 2` binary construction & proof of `thm:binary` (`w_C = 1`) |
| `Papers/arxiv_2502_10178/MambaOrderOneGeneral.lean` | General `Fin S` exact representation `thm:order1` (`d = 2S, N = S, KL = 0`) & binary `S = 2` specialization |
| `Papers/arxiv_2502_10178/LowerBoundLemma.lean` | `lemma:1`, bucket discrepancies & repairs, literal `a.s.` disproof |
| `Papers/arxiv_2502_10178/LowerBound.lean` | Repaired `FiniteStateRecurrentHighProbConvergence` & `thm:lower-bound` |
| `Papers/arxiv_2502_10178/WitnessBlocks.lean` | Block transition weights and streak concentration for the witness machine |
| `Papers/arxiv_2502_10178/WitnessMachine.lean` | Finite-state time-varying epoch estimator `(witnessH, witnessG, witnessS₀)` |
| `Papers/arxiv_2502_10178/WitnessTrace.lean` | Deterministic trace invariants across epochs for `witnessH` |
| `Papers/arxiv_2502_10178/LowerBoundWitness.lean` | Non-vacuity witness `exists_high_prob_finiteStateRecurrent_witness` |
| `Papers/arxiv_2502_10178/MambaLossBridge.lean` | Full Mamba causality, Markov transition bridge, `MambaZero` exact & `ε`-close cross-entropy loss |
| `Papers/arxiv_2502_10178/RecurrentLowerBoundExtras.lean` | Direct `a.s.` and time-invariant negations, `p`-bit/`ℓ_∞` lower bounds, joint non-vacuity witnesses |
| `Papers/arxiv_2502_10178/VocabMarkovDefs.lean` | General `Fin S` order-`k` Markov chain law, `Dir(β)` prior, `vocabOrderKSeqPMF`, recurrent evolution |
| `Papers/arxiv_2502_10178/VocabConcentration.lean` | `VocabFiniteStateRecurrentHighProbConvergence` & uniform Chebyshev concentration (`vocabLaplacianProb_bad_measure_le`) |
| `Papers/arxiv_2502_10178/VocabLowerBound.lean` | `Fin S` (`S ≥ 2`) & `Dir(β)` (`β > 0`) `thm:lower-bound` (`Ω(S^k)`) & `a.s.` / time-invariant disproofs (`appendix.tex:496`) |
| `Papers/arxiv_2502_10178/VocabWitnessMachine.lean` | Finite-state `Fin S` time-varying epoch estimator `(vocabWitnessH, vocabWitnessG, vocabWitnessS₀)` & trace |
| `Papers/arxiv_2502_10178/VocabLowerBoundWitness.lean` | Joint non-vacuity witnesses (`exists_high_prob_vocabFiniteStateRecurrent_witness`) for `S ≥ 2, β > 0` |
| `Papers/arxiv_2502_10178/VocabOrderKOptimality.lean` | Arbitrary-order (`k : ℕ`), arbitrary-`ν`, general `Fin S` (`0 < S`) Bayesian optimality (`Theorem 3`, `appendix.tex:6, 16-59`) & witness |

## Main Formalized Results

| Source reference | Lean declaration | Notes |
| :--- | :--- | :--- |
| `background.tex:10-30, 119` | `orderKChainLaw`, `dirichletKernelPrior`, `laplacianProb`, `vocabLaplacianProb`, `markovSeqPMF_snoc_eq` | Canonical `TauCeti` carriers & Markov transition step |
| `background.tex:55-103`, `theory.tex:13-33` | `mambaLMProb`, `mambaZeroProb`, `mambaVocabLMProb`, `mambaZeroVocabProb`, `mambaLMProb_eq_of_prefix_eq` | Binary & general `Fin S` Mamba / `MambaZero` + causality |
| `background.tex:109`, `appendix.tex:6, 16-59` (`Theorem 3`) | `posteriorNextOneProb_eq_laplacianProb`, `add_beta_minimizes_cross_entropy`, `vocabPosteriorNextPMF_eq_vocabLaplacianProb`, `vocabAddBeta_minimizes_cross_entropy`, `vocabOrderKPosteriorNextPMF_eq_vocabLaplacianProb`, `vocabOrderKAddBeta_minimizes_cross_entropy`, `vocabOrderKAddBeta_minimizes_cross_entropy_uniform`, `vocabOrderKAddBeta_minimizes_cross_entropy_order_one`, `exists_nonvacuous_vocabOrderKLaplacian_optimality` | Arbitrary `k : ℕ` and arbitrary kernel-independent `ν` for binary & general `Fin S` (`0 < S`), plus uniform & `k = 1` specializations and `S = 3, k = 2` non-vacuity witness |
| `theory.tex:40-46`, `appendix.tex:124-154` (`thm:order1`) | `mambaZeroVocab_represents_order1_laplacian`, `mambaZero_represents_order1_laplacian_exact` | Exact zero KL divergence (`d = 2S, N = S, e = 1, w = 2`) |
| `theory.tex:47` (Remark) | `excess_cross_entropy_eq_expected_kl`, `vocabExcessCrossEntropy_eq_expected_kl`, `vocabOrderKExcessCrossEntropy_eq_expected_kl`, `mambaZeroVocab_order1_exact_cross_entropy`, `mambaZero_order1_exact_cross_entropy`, `mambaZero_order1_excess_cross_entropy_le` | Exact optimal loss (`d = 2S`) & `ε`-close loss (`d = 2`) |
| `theory.tex:57`, `appendix.tex:81-116` | `mambaZero_w1_confusable_prob_ne_laplacian`, `mamba_w1_confusable_prob_ne_laplacian` | `w = 1` impossibility on `(0,1,0,1,0,1)` vs `(0,0,0,1,1,1)` |
| `theory.tex:78` | `transitionCount_one_balance` | Order-`1` binary balance `n₁₀ - n₀₁ ∈ {-1, 0, 1}` |
| `appendix.tex:158-405` (`thm:binary`) | `mambaZero_represents_order1_laplacian` | Proved for all `β > 0`, `ε > 0` (`d = N = 2, w_C = 1`) |
| `appendix.tex:441-474` (`lemma:1`) | `lemma1_shannon_entropy_bucket_lower_bound` | Discrete Shannon entropy lower bound |
| `theory.tex:91-94`, `appendix.tex:496` (literal `a.s.`) | `finiteStateRecurrent_not_ae_close`, `finiteStateRecurrent_not_literal_ae`, `finiteStateRecurrent_ae_not_eventually_ae`, `finiteStateRecurrent_dist_not_literal_ae`, `finiteStateRecurrent_joint_error_pos`, `vocabFiniteStateRecurrent_not_literal_ae` | Formal disproofs of literal `a.s.` quantifier (`S = 2` and `S ≥ 2, β > 0`) |
| `appendix.tex:410-413` (time-invariant `(h, g)`) | `finiteStateRecurrent_timeInvariant_not_highProb`, `finiteStateRecurrent_dist_timeInvariant_not_highProb`, `vocabFiniteStateRecurrent_timeInvariant_not_highProb` | Disproofs showing `theory.tex:88-89` time-varying `(h_t, g_t)` is necessary for `ε < 1/2` |
| `theory.tex:84-103`, `appendix.tex:408-492` | `recurrent_card_state_lower_bound`, `recurrent_lower_bound_high_prob`, `recurrent_lower_bound_bit_vec`, `recurrent_lower_bound_dist_high_prob`, `recurrent_lower_bound_dist_bit_vec` | Repaired under time-varying high-probability convergence |
| `appendix.tex:496` (Remark) | `vocab_recurrent_card_state_lower_bound`, `vocab_recurrent_lower_bound_high_prob`, `vocab_recurrent_lower_bound_omega`, `vocab_recurrent_lower_bound_log_eps`, `vocab_recurrent_lower_bound_bit_vec` | General `Fin S` (`S ≥ 2`) & `Dir(β)` (`β > 0`) `d · p ≥ Ω(S^k)` scaling |
| Non-vacuity of `thm:lower-bound` & `appendix.tex:496` | `exists_high_prob_finiteStateRecurrent_witness`, `exists_high_prob_finiteStateRecurrent_dist_witness`, `exists_nonvacuous_recurrent_lower_bound_hypotheses`, `exists_nonvacuous_recurrent_dist_lower_bound_hypotheses`, `exists_high_prob_vocabFiniteStateRecurrent_witness`, `exists_nonvacuous_vocab_recurrent_lower_bound_hypotheses` | Time-varying finite-state machines & joint hypothesis witnesses (`S = 2` and `S ≥ 2, β > 0`) |
