# Formalization of arXiv:2509.01160v1 — *A LYM inequality for product measures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Gal Yehuda and Amir Yehudayoff, *A LYM inequality for product measures*
  ([arXiv:2509.01160v1](https://arxiv.org/abs/2509.01160))
- **Source**: `main.tex` (active text in lines 113–401; lines 402–841
  are commented out in the upstream TeX source)
- **Root module**: `Papers/arxiv_2509_01160.lean` (`Papers.arxiv_2509_01160`)
- **Upstream `PaperLib` foundations authored/extended**:
  - `PaperLib.Probability.AntiConcentration.PoissonBinomial`
- **Upstream `PaperLib` / `TauCeti` foundations reused**:
  - `TauCeti.Probability.Distributions.PoissonBinomial.{Basic,Count,Moments,Transforms}`
    (`TauCeti.Probability.poissonBinomialMeasure`, `poissonBinomialWeight`,
    `variance_id_map_cast_poissonBinomialMeasure`)
  - `PaperLib.Combinatorics.BooleanFunction.Sensitivity`
    (`BooleanFunction.boolSupport`, `BooleanFunction.boolSupportOrderIso`)
  - `PaperLib.Analysis.BooleanFunction.ComplexSpectral`
    (`BooleanFunction.uniformCubeMeasure`, `BooleanFunction.uniformCubeMeasure_singleton`)
  - `PaperLib.Order.MobiusInversion.MaximalChainBound`
    (`PosetChain.IsMaximalChainIcc`, `PosetChain.maximalChainFinsetsIcc`)
  - `PaperLib.Probability.ProbabilityMassFunction.Basic` (`ProbabilityTheory.IsProbDist`,
    `ProbabilityTheory.IsProbDist.toPMF`)
  - `Mathlib.RingTheory.MvPolynomial.Symmetric.Defs` (`Multiset.esymm`, `Finset.esymm_map_val`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *A LYM Inequality For Product Measures*
- **Author(s)**: Gal Yehuda, Amir Yehudayoff
- **Copyright**: Copyright © 2025 Gal Yehuda, Amir Yehudayoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.01160 (`arXiv:2509.01160v1`; Discrete Mathematics (2026), DOI: https://doi.org/10.1016/j.disc.2025.114779)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Reusable Poisson–Binomial Anti-Concentration Infrastructure (`PaperLib.Probability.AntiConcentration.PoissonBinomial`)**:
   - Proves Fourier orthogonality on `[0, 1]`, Fourier inversion
     `ProbabilityTheory.poissonBinomialMeasure_real_singleton_eq_integral_charFun`, the Bernoulli
     characteristic-factor modulus identity
     `ProbabilityTheory.norm_sq_one_sub_add_mul_cexp_two_pi`, the exponential upper bound
     `ProbabilityTheory.norm_charFun_map_cast_poissonBinomialMeasure_le`, the non-asymptotic
     anti-concentration bound
     `ProbabilityTheory.poissonBinomialStdDev_mul_measureReal_singleton_le`
     (`σ · P({k}) ≤ √π / (2 √2)` in both unguarded multiplicative and guarded `0 < σ` division
     forms) via Jordan's inequality and the Gaussian integral, independent event-count corollaries,
     and the asymptotically sharp `1 / √(2π) + ε` threshold theorem
     `ProbabilityTheory.exists_stdDev_ge_poissonBinomialMeasure_real_singleton_le`.
2. **Boolean Cube & Product Measures (`Papers.arxiv_2509_01160.ProductCube`)**:
   - Bridges `Fin n → Bool` and `Finset (Fin n)` directly via
     `BooleanFunction.boolSupport` and `BooleanFunction.boolSupportOrderIso`, factorizes
     coordinate-independent probability measures as Boolean Bernoulli product measures
     (`Papers.arxiv_2509_01160.eq_pi_bernoulliMeasure_of_iIndepFun`,
     `Papers.arxiv_2509_01160.iIndepFun_eval_pi_boolBernoulliMeasure`), proves
     `Papers.arxiv_2509_01160.hasLaw_cubeWeight` identifying Hamming weight with
     `TauCeti.Probability.poissonBinomialMeasure (prodMarginalProb P)`, and develops
     `Papers.arxiv_2509_01160.prodCubeVar`, `Papers.arxiv_2509_01160.prodCubeStdDev`, and
     `Papers.arxiv_2509_01160.IsNontrivialProductMeasure`.
3. **Conditioned Level Distributions & Odds-Symmetric Polynomials (`Papers.arxiv_2509_01160.LevelDist`)**:
   - Formalizes `Papers.arxiv_2509_01160.levelDist P ℓ`,
     `Papers.arxiv_2509_01160.prodOdds P j = p_j / (1 - p_j)`, total probability decomposition
     `Papers.arxiv_2509_01160.measureReal_eq_sum_cubeWeight_mul_cond`, and exact conditional
     singleton formulas `Papers.arxiv_2509_01160.levelDist_real_singleton_eq_div_esymm` using
     Mathlib's `Multiset.esymm` (`Finset.esymm_map_val`), verified by concrete asymmetric `Fin 2`
     witnesses (`Papers.arxiv_2509_01160.productCube_fin2_nontrivial_witness`,
     `Papers.arxiv_2509_01160.productCube_fin2_trivial_witness`).
4. **Markov Level Coupling (`Papers.arxiv_2509_01160.StepCoupling`)**:
   - Defines `Papers.arxiv_2509_01160.couplingKernelWeight` ($h_{s, j}$), proves the exact row and
     column normalizations
     `Papers.arxiv_2509_01160.sum_compl_prodOdds_mul_couplingKernelWeight` and
     `Papers.arxiv_2509_01160.sum_couplingKernelWeight_erase`, exposes the one-step transition
     probability `Papers.arxiv_2509_01160.couplingStepProb` and joint coupling measure
     `Papers.arxiv_2509_01160.stepCouplingDist` with full singleton, support, and marginal APIs
     (`stepCouplingDist_singleton`, `stepCouplingDist_real_singleton`,
     `stepCouplingDist_singleton_ne_zero_iff`, `stepCouplingDist_support_measure_eq_one`,
     `stepCouplingDist_map_fst`, `stepCouplingDist_map_snd`), and proves Proposition
     `\label{prop:Probconst}` in both Finset
     (`Papers.arxiv_2509_01160.exists_levelStep_coupling_finset`) and Boolean-cube
     (`Papers.arxiv_2509_01160.exists_levelStep_coupling`) forms.
5. **Maximal Chain Distribution (`Papers.arxiv_2509_01160.ChainCoupling`)**:
   - Constructs the exposed maximal-chain measure `Papers.arxiv_2509_01160.chainDist` by iterated
     Markov extension, establishes its full singleton and pair-marginal API (`chainDist_def`,
     `chainDist_singleton`, `chainDist_real_singleton`, `chainDist_singleton_ne_zero_iff`,
     `chainDist_map_eval`, `chainDist_map_pair`), proves Lemma `\label{lem:distChain}`
     (`Papers.arxiv_2509_01160.exists_maximalChain_dist_finset`,
     `Papers.arxiv_2509_01160.exists_maximalChain_dist`) uniformly for all `n : ℕ` (bridged to
     `PosetChain.IsMaximalChainIcc`), and verifies an asymmetric `Fin 3` witness
     (`Papers.arxiv_2509_01160.chainCoupling_fin3_witness`).
6. **Product-Measure LYM, Sperner, Anti-Concentration & Asymptotic Remark (`Papers.arxiv_2509_01160.SpernerLYM`)**:
   - Proves Theorem `\label{thm:LYM}`
     (`Papers.arxiv_2509_01160.product_measure_lym_inequality_finset`,
     `Papers.arxiv_2509_01160.product_measure_lym_inequality`) by integrating the at-most-one
     antichain intersection indicator over `chainDist`, and deduces Theorem `\label{thm:sperner}`
     (`Papers.arxiv_2509_01160.product_measure_sperner`,
     `Papers.arxiv_2509_01160.product_measure_sperner_finset`).
   - Bridges `BooleanFunction.uniformCubeMeasure (Fin n)` to the `p ≡ 1/2` Bernoulli product measure
     (`Papers.arxiv_2509_01160.uniformCubeMeasure_eq_pi_boolBernoulliMeasure`) to deduce classical
     LYM and Sperner (`#𝒜 ≤ n.choose (n / 2)`) directly from
     `product_measure_lym_inequality_finset` and `product_measure_sperner`.
   - Proves Theorem `\label{thm:anticon}` in unguarded multiplicative form
     (`Papers.arxiv_2509_01160.product_measure_anticoncentration_mul`), guarded division form
     (`Papers.arxiv_2509_01160.product_measure_anticoncentration`), non-triviality + `0 < n`
     combined antichain bound (`Papers.arxiv_2509_01160.product_measure_sperner_anticoncentration`),
     and the asymptotic `1 / √(2π) + ε` Remark
     (`Papers.arxiv_2509_01160.product_measure_anticoncentration_asymptotic`), along with a
     non-uniform-weight `Fin 3` joint non-vacuity witness
     (`Papers.arxiv_2509_01160.spernerLYM_fin3_joint_witness`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (`123–138, 215–216`): cube antichains, `P`, `p_j`, non-triviality, `σ_P^2` | `ProductCube.lean` | `BooleanFunction.boolSupportOrderIso`, `Papers.arxiv_2509_01160.cubeWeight`, `Papers.arxiv_2509_01160.isAntichain_le_iff_image_boolSupport`, `Papers.arxiv_2509_01160.prodMarginalProb`, `Papers.arxiv_2509_01160.IsNontrivialProductMeasure`, `Papers.arxiv_2509_01160.prodCubeVar`, `Papers.arxiv_2509_01160.prodCubeStdDev` |
| Sec. 1 (`195–197, 229–230`) & Sec. 2 (`257–272`): `P_ℓ`, odds `q_j`, `g_ℓ(q)` | `LevelDist.lean` | `Papers.arxiv_2509_01160.levelDist`, `Papers.arxiv_2509_01160.measureReal_eq_sum_cubeWeight_mul_cond`, `Papers.arxiv_2509_01160.prodOdds`, `Multiset.esymm`, `Papers.arxiv_2509_01160.measureReal_cubeWeight_eq_prod_one_sub_mul_esymm`, `Papers.arxiv_2509_01160.levelDist_real_singleton_eq_div_esymm` |
| Sec. 1 (`125–128, 166–173`): classical uniform LYM and Sperner at `p ≡ 1/2` | `SpernerLYM.lean` | `BooleanFunction.uniformCubeMeasure`, `Papers.arxiv_2509_01160.uniformCubeMeasure_eq_pi_boolBernoulliMeasure`, `Papers.arxiv_2509_01160.classical_lym_of_product_measure`, `Papers.arxiv_2509_01160.classical_sperner_real_of_product_measure`, `Papers.arxiv_2509_01160.classical_sperner_of_product_measure` |
| Sec. 1 (`152–160`), Sec. 2 (`345–351`), Thm. `\label{thm:sperner}` | `SpernerLYM.lean` | `Papers.arxiv_2509_01160.product_measure_sperner`, `Papers.arxiv_2509_01160.product_measure_sperner_finset`, `Papers.arxiv_2509_01160.product_measure_sperner_anticoncentration` |
| Sec. 1 (`176–182`), Sec. 2 (`326–341`), Thm. `\label{thm:LYM}` | `SpernerLYM.lean` | `Papers.arxiv_2509_01160.product_measure_lym_inequality_finset`, `Papers.arxiv_2509_01160.product_measure_lym_inequality` |
| Sec. 2 (`234–312`), Prop. `\label{prop:Probconst}` | `StepCoupling.lean` | `Papers.arxiv_2509_01160.couplingKernelWeight`, `Papers.arxiv_2509_01160.sum_compl_prodOdds_mul_couplingKernelWeight`, `Papers.arxiv_2509_01160.sum_couplingKernelWeight_erase`, `Papers.arxiv_2509_01160.couplingStepProb`, `Papers.arxiv_2509_01160.stepCouplingDist`, `Papers.arxiv_2509_01160.exists_levelStep_coupling_finset`, `Papers.arxiv_2509_01160.exists_levelStep_coupling` |
| Sec. 1 (`191–202`), Sec. 2 (`317–321`), Lem. `\label{lem:distChain}` | `ChainCoupling.lean` | `Papers.arxiv_2509_01160.chainDist`, `Papers.arxiv_2509_01160.chainDist_maximalChain_measure_eq_one`, `Papers.arxiv_2509_01160.chainDist_map_eval`, `Papers.arxiv_2509_01160.chainDist_map_pair`, `Papers.arxiv_2509_01160.exists_maximalChain_dist_finset`, `Papers.arxiv_2509_01160.exists_maximalChain_dist` |
| Sec. 1 (`211–219`), Sec. 3 (`363–395`), Thm. `\label{thm:anticon}` | `PoissonBinomial.lean`, `SpernerLYM.lean` | `Papers.arxiv_2509_01160.product_measure_anticoncentration_mul`, `Papers.arxiv_2509_01160.product_measure_anticoncentration`, `Papers.arxiv_2509_01160.product_measure_anticoncentration_exists`, `Papers.arxiv_2509_01160.product_measure_anticoncentration_of_nontrivial` |
| Sec. 3 (`397–400`), Asymptotic `Remark` (`1 / √(2π) + ε`) | `PoissonBinomial.lean`, `SpernerLYM.lean` | `ProbabilityTheory.exists_stdDev_ge_poissonBinomialMeasure_real_singleton_le`, `Papers.arxiv_2509_01160.product_measure_anticoncentration_asymptotic_mul`, `Papers.arxiv_2509_01160.product_measure_anticoncentration_asymptotic` |

## Module Breakdown

| Module / File | Lines |
|:--- | ---: |
| `Papers/arxiv_2509_01160/ProductCube.lean` | 588 |
| `Papers/arxiv_2509_01160/LevelDist.lean` | 555 |
| `Papers/arxiv_2509_01160/StepCoupling.lean` | 898 |
| `Papers/arxiv_2509_01160/ChainCoupling.lean` | 788 |
| `Papers/arxiv_2509_01160/SpernerLYM.lean` | 764 |
| `Papers/arxiv_2509_01160.lean` | 127 |
