# On Boolean PCSPs with Polynomial Threshold Polymorphisms (`arXiv:2509.26248`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Katzper Michno, *"On Boolean PCSPs with Polynomial Threshold Polymorphisms"* (`arXiv:2509.26248`), proving all original results of the paper and all cited complexity-theoretic, probabilistic, and analytic theorems used in its proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. The conditional hardness results (**Proposition 2.2**, **Theorem 1.14**, and **Theorem 1.21**) take the open Rich 2-to-1 Conjecture (`RichTwoToOneConjecture`, Conjecture 1.12) explicitly as a `Prop` hypothesis.

## Source & Attribution

- **Title**: *On Boolean PCSPs with Polynomial Threshold Polymorphisms*
- **Author(s)**: Katzper Michno
- **Copyright**: Copyright © 2025 Katzper Michno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26248 (`arXiv:2509.26248v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):** `Papers.arxiv_2509_26248.RichTwoToOneConjecture` (Conjecture 1.12, passed explicitly as a `Prop` binder to `proposition_pmc_npHard`, `theorem_randomTwoToOne_npHard`, and `theorem_ptf_largeInfluence_npHard`).

## Main Results & Paper-to-Lean Map

All declarations live in `namespace Papers.arxiv_2509_26248` and are exported via `Papers/arxiv_2509_26248.lean`.

| Paper item (`arXiv:2509.26248`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Example 1.1 (`3-SAT`, `s.introduction.tex:21`) | `ThreeSATRel`, `threeSATStructure`, `example_3sat_hom_iff` | `Defs`, `Dichotomy` |
| Example 1.2 (`3-COLORING`, `s.introduction.tex:25`) | `completeGraphStructure`, `approxColoringTemplate`, `example_3coloring_hom_iff`, `example_3coloring_instances` | `Defs`, `Dichotomy` |
| Definitions 1.3, 1.4, 1.8, 1.9 & Conditions 1.5, 1.7, 1.10 (Polymorphisms, minors, minions, choice conditions) | `RelStructure`, `PCSPTemplate`, `PCSP`, `IsRelPolymorphism`, `Minion`, `Pol`, `SingleChoiceCondition`, `MultipleChoiceCondition`, `LayeredChoiceCondition` | `Defs` |
| Theorem 1.11 (BWZ21 Cor. 4.2, `s.introduction.tex:163`) | `pcsp_mem_promiseNP`, `theorem_layeredChoice_npHard` | `LayeredHardness` |
| Conjecture 1.12 & Condition 1.13 (`s.introduction.tex:173-189`) | `GapRichTwoToOne`, `RichTwoToOneConjecture`, `RandomTwoToOneCondition` | `Defs` |
| Theorem 1.14 (`s.introduction.tex:193`) | `theorem_randomTwoToOne_npHard` | `RandomCondition` |
| Definition 1.15 & Theorem 1.16 (BGWZ20 Thm. 2, `s.introduction.tex:199-213`) | `IsThresholdFun`, `IsSymmetricFun`, `theorem_blpAffine_symmetric_polyTime` | `Defs`, `BLPAffine` |
| Definition 1.17 & Example 1.18 (`s.introduction.tex:223-242`) | `biasedInfluence`, `example_influence_collapse` | `BiasedFourier` |
| Definition 1.19 (`s.introduction.tex:246`) | `MultilinearPoly`, `polyEval`, `polyThreshold`, `IsPTFDeg` | `Defs` |
| Theorem 1.20 (`s.introduction.tex:265`) | `theorem_positivePTF_dichotomy`, `theorem_positivePTF_dichotomy_zero` | `Dichotomy` |
| Theorem 1.20 Extended (`s.positive_polynomials.tex:37`) | `theorem_positivePTF_dichotomy_extended` | `Dichotomy` |
| Theorem 1.21 (`s.introduction.tex:283`) | `theorem_ptf_largeInfluence_npHard` | `PTFHardness` |
| Proposition 1.22 (`s.introduction.tex:293`) | `influence_preservation_twoToOne` | `InfluencePreservation` |
| Definition 2.1 & Proposition 2.2 (`s.random_condition.tex:17-33`) | `PMC`, `GeneralPMC`, `polyTimeReducible_pmc_pcsp`, `proposition_pmc_npHard` | `Defs`, `BBKOIndicator`, `RandomCondition` |
| Definitions 3.1–3.3 (`s.positive_polynomials.tex:3-32`) | `IsPositivePTF`, `IsNormalizedPosRep`, `coordWeight`, `RegularityCondition` | `Defs` |
| Proposition 3.4 (`s.positive_polynomials.tex:56`) | `proposition_regularity_gives_thresholds` | `PositivePTF` |
| Definition 3.5 & Lemma 3.6 (BGS21 Lem. 3.4, `s.positive_polynomials.tex:62-81`) | `shapleyValue`, `shapleyValue_eq_integral_pivotal`, `lemma_small_shapley_gives_threshold_minor` | `Defs`, `BiasedKKL` |
| Lemma 3.7 (`s.positive_polynomials.tex:85`) | `lemma_similar_coeffs_small_shapley` | `PositivePTF` |
| Theorem 3.8 (McDiarmid's inequality, `s.positive_polynomials.tex:146`) | `theorem_mcdiarmid` | `PositivePTF` |
| Proposition 3.9, Definition 3.10 & Lemma 3.11 (`s.positive_polynomials.tex:192-210`) | `IsHeavySet`, `lemma_exists_heavy_set`, `proposition_irregularity_layeredChoice` | `Defs`, `PositivePTF` |
| Definition 4.1, Proposition 4.2 & Corollary 4.3 (`s.influence.tex:7-64`) | `biasedChi`, `biasedFourierCoeff`, `biasedInfluence_eq_sum_fourierCoeff_sq`, `biasedInfluence_eq_mul_expect_sq_flip`, `biasedInfluence_bool_eq_mul_prob_flip`, `biasedTotalInfluence_eq_sum_card_mul_sq` | `BiasedFourier` |
| Definition 4.5 & Lemmas 4.6–4.8 (`s.influence.tex:92-189`) | `pullbackWeight`, `pullbackWeight_ge_const_mul_bernoulliWeight`, `biasedInfluence_glueLastPair`, `pullbackAverage_ge_of_totalInfluence_le` | `BiasedFourier`, `PullbackDistribution` |
| Definitions 4.11, 4.13 & Proposition 4.12 (`s.influence.tex:322-361`) | `biasedNoiseOp`, `biasedNoiseSensitivity`, `biasedNoiseOp_eq_sum`, `biasedFourierCoeff_biasedNoiseOp` | `BiasedFourier` |
| Theorem 4.14 (HKM09 Thm. 1.3, `s.influence.tex:365`) | `theorem_ptf_noiseSensitivity_le` (via `GaussianBonami`, `CarberyWright`, `PTFNoiseSensitivity`) | `PTFHardness` |
| Propositions 4.15 & 4.16 (`s.influence.tex:374-409`) | `proposition_ptf_low_degree_concentrated`, `proposition_ptf_minion_randomTwoToOne` | `PTFHardness` |
| Non-vacuity witnesses | `witness_tractable_positivePTF`, `witness_npComplete_positivePTF`, `constFalseTemplate_witness` | `Dichotomy` |

## Module Structure

- `Defs.lean`: Core definitions of relational structures, PCSPs, minions, choice conditions, minor conditions (`PMC`), Rich 2-to-1 Label Cover, PTFs, positive PTFs, coordinate weights, regularity, heavy sets, and Shapley values.
- `BiasedFourier.lean`: `p`-biased Boolean Fourier basis, Parseval/Plancherel, coordinate and total influence formulas, `p`-biased noise operator and noise sensitivity, and Example 1.18.
- `PullbackDistribution.lean` & `InfluencePreservation.lean`: Pull-back distribution density bound (Lemma 4.6), pair-gluing bound (Lemma 4.7), pullback expectation preservation (Lemma 4.8), and Proposition 1.22.
- `ConnectedComponents.lean`, `BBKOIndicator.lean`, `RandomCondition.lean`, `LayeredHardness.lean`: Multi-tape Turing machine reductions for `PMC` / `GeneralPMC`, BBKO21 indicator-structure reduction to `PCSP`, Proposition 2.2, Theorem 1.14, `PromiseNP` membership, and Theorem 1.11 via Dinur–Guruswami–Khot–Regev layered Label Cover.
- `GaussianBonami.lean`, `CarberyWright.lean`, `PTFNoiseSensitivity.lean`, `PTFHardness.lean`: Gaussian hypercontractivity/Bonami inequality, multilinear Carbery–Wright anticoncentration, Harsha–Klivans–Meka PTF noise sensitivity bound (Theorem 4.14), Propositions 4.15–4.16, and Theorem 1.21.
- `BiasedKKL.lean` & `PositivePTF.lean`: `p`-biased KKL/Margulis–Russo integral representation of Shapley values, Lemma 3.6 (BGS21 Lemma 3.4), Lemma 3.7, McDiarmid's inequality (Theorem 3.8, via `TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences`), Proposition 3.4, Lemma 3.11, and Proposition 3.9.
- `ModularHNF.lean` & `IntLinearSolve.lean`: Domich–Kannan–Trotter modulo-`D` Hermite Normal Form and polynomial-time integer linear system feasibility decider (`intLinearFeasible`).
- `EllipsoidRounding.lean`, `EllipsoidAlgorithm.lean`, `EllipsoidPolyTime.lean`: Elementary Löwner-order and finite-precision rounding analysis of Khachiyan's ellipsoid method, yielding `lpFeasibility_mem_P`.
- `BLPAffineRelaxation.lean` & `BLPAffine.lean`: Executable BLP + Affine IP relaxation, polynomial-time Turing machine certificate, and Completeness/Soundness proof of Theorem 1.16 (BGWZ20 Theorem 2).
- `Dichotomy.lean`: Assembly of Theorems 1.20 and 1.20 Extended, Examples 1.1–1.2, and unconditional non-degenerate joint-hypothesis witnesses.

## Formalization Notes

1. **Influence scaling in Example 1.18** (`s.introduction.tex:241`, `arXiv:2509.26248`): Under the `{0, 1}`-valued convention of Definition 1.17 and Proposition 4.2 (`Inf^{(p)}_i[f] = p(1 - p) · Pr[f(x) ≠ f(x ⊕ i)]`), the 4-ary function `f` of Example 1.18 has `Inf^{(1/2)}_1[f] = 3/16` (and `1/16` on coordinates `2, 3, 4`), which differs by the constant factor `p(1 - p) = 1/4` from the `±1`-valued figures `3/4` and `1/4` stated in the text; after identifying coordinates `2, 3, 4`, the influence drops to `0` under either convention. This is verified in `Papers.arxiv_2509_26248.example_influence_collapse`.
2. **Degree-`0` boundary in Theorem 1.20 Extended** (`s.positive_polynomials.tex:37-44`, `arXiv:2509.26248`): The extended dichotomy statement writes `k ≥ 0`, whereas Condition 3.3 (`k`-regularity, `s.positive_polynomials.tex:27-32`) assumes `k ≥ 1` and requires normalized unbiased degree-`≤ k` representations (`Q(∅) = 0`, `∑_S Q(S) = 1`). For `k = 0`, every unbiased degree-`0` polynomial is identically zero and cannot be normalized, so `RegularityCondition 0 M` fails for every Boolean minion `M` (`Papers.arxiv_2509_26248.not_regularityCondition_zero`), even for non-degenerate tractable `PTF_0^+` templates (`Papers.arxiv_2509_26248.constFalseTemplate_witness`). We accordingly prove the regularity-characterization dichotomy for all `k ≥ 1` (`theorem_positivePTF_dichotomy_extended`), the separate `k = 0` tractability theorem (`theorem_positivePTF_dichotomy_zero`, where every polymorphism is constant and hence symmetric), and the unconditional `k ≥ 0` dichotomy (`theorem_positivePTF_dichotomy`).
3. **Unused background citations (Theorem 1.6 and Lemma 4.4)**: The Bulatov–Zhuk CSP Dichotomy Theorem (Theorem 1.6, `s.introduction.tex:109-115`) is cited solely as historical background in Section 1, and Lemma 4.4 (BKM21 Lemma 23) is cited purely for comparison with Proposition 1.22; neither is invoked by any proof in the paper, so both are omitted. Every external theorem actually used in the proofs (BWZ21 Corollary 4.2, BGWZ20 Theorem 2, BGS21 Lemma 3.4, McDiarmid's inequality, and HKM09 Theorem 1.3) is proved in full under standard Lean axioms.
