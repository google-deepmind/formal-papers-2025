# QuantumBoost (`arXiv:2510.05089`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amira Abbas, Yanlin Chen, Tuyen Nguyen, and Ronald de Wolf,
*"QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak hypotheses"*
(`arXiv:2510.05089`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2510_05089`.

## Source & Attribution

- **Title**: *QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak hypotheses*
- **Author(s)**: Amira Abbas, Yanlin Chen, Tuyen Nguyen, Ronald de Wolf
- **Copyright**: Copyright © 2025 Amira Abbas, Yanlin Chen, Tuyen Nguyen, Ronald de Wolf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05089v1 (`arXiv:2510.05089v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Result Map

Modules under `Papers/arxiv_2510_05089/` (`Papers.arxiv_2510_05089.*`):

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Def. 3 (`def:highmeasures`), Def. 4 (`def:smoothness`), Fact 5 (`fact:density`) | `Bregman.lean` | `IsDiscreteMeasure`, `IsHighDensity`, `IsSmooth`, `inducedDist_isSmooth`, `smooth_to_highDensity` |
| Def. 6 (KL divergence & Bregman projection) | `Bregman.lean` | `klDivReal`, `klDivENN`, `klDiv_toFinMeasure_eq_klDivENN`, `IsBregmanProjection`, `existsUnique_bregmanProjection` |
| Theorem 7 (`thm:bregman`, Generalized Pythagorean) | `Bregman.lean` | `bregman_pythagorean` |
| Lemma 8 (`lem:implicit_rep`, Implicit representation) | `Bregman.lean` | `scaleClip`, `exists_smallest_scaleClip_density_eq`, `isBregmanProjection_scaleClip` |
| Def. 9 (`defn_approx`, Approximate Bregman projection) | `Bregman.lean` | `IsApproxBregmanProjection`, `isApproxBregmanProjection_scaleClip` |
| Fact 10 (`identity:KLRE`, KL–RE identity) | `Bregman.lean` | `relEntropy`, `klDivReal_eq_relEntropy` |
| Section 2.3 PAC definitions (Def. 11, `main.tex:361-393`) | `PACLearning.lean` | `PACConceptClass`, `PACSample`, `PACLearner`, `pacError`, `IsPACLearner`, `IsRPACLearner`, `VCDim`, `HasFiniteVC`, `empMiscount`, `empError` (1:1 recalls of `Cslib.MachineLearning.PACLearning`) |
| Claim 12 (`main.tex:372-374`, VC-dimension of `H̄`) | `PACLearning.lean` | `majVote`, `majClass`, `growthFunction_majClass_le`, `vcDim_majClass_le` |
| Claim 13 (`claim:errors`, `main.tex:394-399`, Uniform convergence) | `PACLearning.lean` | `vc_generalization_empirical_bound` |
| Theorem 14 (`thm:amplitude_estimation`, `main.tex:406-416`, BHMT00) | `QuantumUnitary.lean`, `AmplitudeEstimation.lean` | `aaIterate`, `qftOnFirst`, `qftInvOnFirst`, `ctrlIterate`, `aeFinalState`, `aePMF`, `aeEstimate`, `medianOfFin`, `aePMF_good_ge_three_fifths`, `amplitude_estimation` |
| Theorem 15 (`thm:state_prep`, `main.tex:420-425`, Izdebski–de Wolf) | `QuantumSubroutines.lean` | `controlledRotUnitary`, `meanEstUnitary`, `targetQuantumState`, `state_preparation` |
| Theorem 16 (`thm:mean_estimate`, `main.tex:430-432` & `709-741`) | `QuantumSubroutines.lean` | `meanEstPrecision`, `mean_estimation` |
| Lemma 17 (`lem:approx`, `main.tex:464-469`, Barak–Hardt–Kale) | `ApproxProjection.lean` | `noisyBinSearch`, `classicalMeanEstPMF`, `classicalApproxProjPMF`, `approx_bregman_classical` |
| Lemma 18 (`lem:RE_approx`, `main.tex:512-524` & `747-807`) | `Bregman.lean` | `re_approx_counterexample`, `re_approx_of_weight_eq`, `re_approx_of_scaleClip` |
| Algorithms 1 & 2 (`alg:kale_smoothboost`, `alg:lqb`) | `QuantumBoost.lean`, `QuantumBoostAnalysis.lean` | `lossVec`, `multUpdate`, `implicitMeasure`, `ValidProjScales`, `quantumBoostLoopPMF`, `quantumBoostPMF`, `quantumBoostPMF_empirical_error` |
| Theorem 19 (`thm:regret_lqb`, `main.tex:528-568`) | `QuantumBoost.lean` | `potential_update_step`, `quantumBoost_regret_bound` |
| Theorem 20 (`thm:error_bound`, `main.tex:572-620`) | `QuantumBoost.lean` | `quantumBoost_empirical_error` |
| Corollary 21 (`cor:generror`, `main.tex:624-633`) | `QuantumBoostAnalysis.lean` | `generror_literal_d_counterexample`, `qbSampleSize`, `vc_bound_le_half_delta`, `quantumBoost_generalization_error`, `quantumBoostPMF_generalization_error` |
| Theorem 22 (`thm:quantum_approx`, `main.tex:638-650`) | `ApproxProjection.lean` | `quantumMeanEstPMF`, `quantumApproxProjPMF`, `approx_bregman_quantum` |
| Theorem 23 (`main.tex:654-676`, Overall runtime) | `QuantumBoost.lean`, `QuantumBoostAnalysis.lean` | `exp_neg_three_le_one_sub_pow_qbInterval`, `exists_bregmanProjection_scale_le_21`, `quantumBoost_runtime` |

## Upstream Reuse

The formalization directly reuses and bridges canonical upstream libraries:

- **`Mathlib`**: `InformationTheory.klDiv` (`klDiv_toFinMeasure_eq_klDivENN`), `EuclideanSpace`,
  `LinearIsometryEquiv`, `PMF`, `MeasureTheory.Measure.pi`, `Real.sin_gt_sub_cube`, `List.insertionSort`.
- **`Cslib`**: `Cslib.MachineLearning.PACLearning.{Defs, VCDimension, VersionSpace}` (1:1 recalls in
  `PACLearning.lean`).
- **`CslibFrontier`**:
  - `CslibFrontier.MachineLearning.PACLearning.{VCDimension, GrowthFunction, VCUniformConvergence}`
    (`SetShatters`, `growthFunction_le_exp_one_mul_div_pow`,
    `measure_pi_exists_le_abs_empiricalMiscount_div_sub_error_le`).
  - `CslibFrontier.MachineLearning.Boosting.AdaBoost` (`weightedError`, bridged via
    `innerDist_lossReal_eq_one_sub_weightedError`).
  - `CslibFrontier.Foundations.Quantum.Measurement` (`ket`, `measure`, `measure_apply`).
  - `CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch` (`le_sum_sin_sq`).
  - `CslibFrontier.Probability.{Product, Concentration, PMF.Event}` (`PMF.pi`,
    `pi_sum_le_mean_sub_card_mul`, `toOuterMeasure_ne_top`).

## Formalization Notes

During formalization of `arXiv:2510.05089v1`, three mathematical adjustments relative to the compiled
preprint (`main.tex`) were identified and verified under standard Lean axioms:

1. **Lemma 18 (`lem:RE_approx`, `main.tex:512-524` & Appendix A.2 `main.tex:747-807`, `arXiv:2510.05089v1`)**:
   - *Observation*: The literal statement of Lemma 18 omits the condition $|M^*| = \varepsilon m$
     (invoked in the proof at `main.tex:775`: *"Since $|M_E| = |M^*| = \varepsilon m$"*) and allows
     an arbitrary $(\zeta \varepsilon m)$-approximate Bregman projection $M^{t+1}$ even when
     $|N^{t+1}| > \varepsilon m$ (where $M^* = N^{t+1}$ has $|M^*| > \varepsilon m$). Without either
     $|M^*| = \varepsilon m$ or the scaling form $M^{t+1} = \min(1, \tilde{c} \cdot N^{t+1})$, the
     stated inequality $\mathrm{RE}(D_E \| D^{t+1}) - \mathrm{RE}(D_E \| D^*) \le \zeta$ does not
     hold in general.
   - *Counterexample*: `Papers.arxiv_2510_05089.re_approx_counterexample` constructs a witness on
     `Fin 2` with $\varepsilon = 1/2$, $\zeta = 1/4$, $M_E = (1, 0)$, $N = M^* = (1, 1)$, and
     $\widetilde{M} = (1/2, 1)$ satisfying all hypotheses of the literal statement yet yielding
     $\mathrm{RE}(D_E \| D_{\widetilde{M}}) - \mathrm{RE}(D_E \| D_{M^*}) = \log(3/2) > 1/4 = \zeta$.
   - *Sharp repairs*: `Papers.arxiv_2510_05089.re_approx_of_weight_eq` proves the bound under the
     proof's assumption $|M^*| = \varepsilon |X|$ (dropping the auxiliary equality
     $|M^{t+1}| = (1 + \zeta)\varepsilon m$ from `main.tex:771`), and
     `Papers.arxiv_2510_05089.re_approx_of_scaleClip` proves the bound unconditionally for every
     scaling projection $M^{t+1} = \min(1, \tilde{c} \cdot N^{t+1})$ with $\tilde{c} \ge 1$ and
     $\varepsilon \le \mu(M^{t+1}) \le (1 + \zeta)\varepsilon$ — even when $|N^{t+1}| > \varepsilon m$.
     Theorem 19 (`quantumBoost_regret_bound`) and all downstream results are proved unconditionally
     using `re_approx_of_scaleClip`.

2. **Corollary 21 (`cor:generror`, `main.tex:624-633`, also Informal Theorem 2 `main.tex:214-219` and Theorem 23 `main.tex:655`, `arXiv:2510.05089v1`)**:
   - *Observation*: The stated sample complexity $m = \Theta((d \log(d / (\delta \varepsilon)) + \log(1/\delta)) / \varepsilon^2)$
     uses $d = \mathrm{VC\text{-}dim}(\mathcal{H})$ (the weak learner's hypothesis class) rather than
     $\bar{d} = \mathrm{VC\text{-}dim}(\bar{\mathcal{H}}) = \tilde{O}(T d)$ from Claim 12
     (`main.tex:372-374`). Because a hypothesis class of constant VC-dimension `3` can weakly learn
     every Boolean function on `Fin N` with edge $\gamma = 1/(2N)$, a sample size independent of
     $T$ (or $\gamma$) cannot guarantee generalization across all target concepts.
   - *Counterexample*: `Papers.arxiv_2510_05089.generror_literal_d_counterexample` proves that
     for every constant $C > 0$, setting $d = 3$, $\varepsilon = 1/8$, $\delta = 1/16$,
     $m = \lceil C (d \log(d / (\delta \varepsilon)) + \log(1 / \delta)) / \varepsilon^2 \rceil$,
     $N = \max(3, 2m + 1)$, $\mathcal{H} = \mathrm{singletonClass}\;N$ ($\mathrm{VC\text{-}dim} = 3$),
     and $\gamma = 1 / (2N)$ yields a valid $\gamma$-weak learner for every $f : \mathrm{Fin}\;N \to \mathrm{Bool}$
     and every distribution $D$, yet every randomized learner/booster fails with joint probability
     $\ge 1/8 > 1/16 = \delta$ on some $f$.
   - *Sharp repair*: `Papers.arxiv_2510_05089.quantumBoost_generalization_error` and
     `Papers.arxiv_2510_05089.quantumBoostPMF_generalization_error` prove the generalization bound
     (including the joint failure probability $\le \delta$ over training sample and internal
     randomness) using $\bar{d} = \mathrm{VC\text{-}dim}(\mathrm{majClass}\;\mathcal{H}\;T) \le \lfloor 3 T d \log(3 T) \rfloor$
     and $m \ge \mathrm{qbSampleSize}\;\bar{d}\;\varepsilon\;\delta = \Theta((\bar{d} \log(1/\varepsilon) + \log(1/\delta)) / \varepsilon^2)$,
     matching `main.tex:231` and Table 1. QuantumBoost's overall runtime $\tilde{O}(W / (\sqrt{\varepsilon}\gamma^4))$
     (`quantumBoost_runtime`) is unaffected.

3. **Appendix A.1 proof constant (`thm:mean_estimate`, `main.tex:730-739`, `arXiv:2510.05089v1`)**:
   - *Observation*: The statement of Theorem 16 (`thm:mean_estimate`) holds as written and is proved
     verbatim in `Papers.arxiv_2510_05089.mean_estimation`. In the proof (`main.tex:731-739`),
     choosing $|\lambda - \sqrt{\mu}| \le \sqrt{\varepsilon}\zeta / 2$ yields
     $(2\sqrt{\mu} + \sqrt{\varepsilon}\zeta / 2)(\sqrt{\varepsilon}\zeta / 2)$, which can exceed
     $\mu \zeta$ when $\mu = \varepsilon / 2$ because $\sqrt{\varepsilon} = \sqrt{2\mu}$. Tightening
     the amplitude-estimation precision by a constant factor of `2` to
     `meanEstPrecision ε ζ = ⌈4 / (√ε · ζ)⌉₊` (`|λ - √μ| ≤ √ε · ζ / 4`) makes the bound hold
     strictly with the same $O(\log(1 / \delta) / (\sqrt{\varepsilon}\zeta))$ query complexity.

*Formalization modeling notes*:
- **Countable domain for VC uniform convergence**: `vc_generalization_empirical_bound`,
  `quantumBoost_generalization_error`, and `quantumBoostPMF_generalization_error` assume
  `[Countable α]` for measurability of uniform-convergence events via `CslibFrontier`, covering all
  discrete, finite, and bitstring domains (e.g., $\mathcal{X} = \{0,1\}^n$ as in `main.tex:182,275`).
- **Unitary / query-level quantum model**: Theorems 14, 15, 16, 22, and 23 construct explicit
  Hilbert-space `LinearIsometryEquiv` unitaries and prove exact oracle-query counts and algebraic
  runtime sums matching all exponents in `main.tex`, abstracting over elementary gate-set
  compilation and QCROM/RAM machine encodings (`main.tex:271-285`).
