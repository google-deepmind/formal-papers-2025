# Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State (`arXiv:2512.03333v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, perturbation bounds, sample-complexity guarantees, and information-theoretic minimax lower bounds from *"Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State"* (`arXiv:2512.03333v2`), inside `namespace Papers.arxiv_2512_03333`.

## Formalization Notes

This note records mathematical discrepancies identified in `sn-article.tex` (`arXiv:2512.03333v2`) together with verified counterexamples and adjusted formulations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Non-real TT cores in the MPS-to-TT formula (`sn-article.tex:381–386`, Eq. (13))**
   - *Discrepancy*: Contracting the literal single-qubit Pauli matrices `σ^i` against `F_k ⊗ \bar{F}_k` (`Papers.arxiv_2512_03333.mpsPairTT`) need not yield real entries, even when all MPS cores `F_k` are real.
   - *Witness*: `Papers.arxiv_2512_03333.exists_real_mps_mpsPairTT_nonreal` constructs an `n = 2`, bond-rank-`2` real MPS whose `mpsPairTT` core has imaginary part `1 / √2` on the Pauli-`Y` (`i = 2`) off-diagonal bond pair.
   - *Repair*: Conjugate the `m × m` bond matrices by the orthonormal Hermitian basis `Papers.arxiv_2512_03333.hermBasis` (`Papers.arxiv_2512_03333.mpsRealTT`), preserving `coeffTensor (ketbra F.eval)` with strictly real cores (`Papers.arxiv_2512_03333.mpsRealTT_eval`).

2. **Zero block length `L = 0` at `r_max = 1` (`sn-article.tex:954`, Proposition 5)**
   - *Discrepancy*: Defining `L = ⌈log₂(r_max)⌉` yields `L = 0` when `r_max = 1`, collapsing length-`L` merged blocks to zero sites (`4^0 = 1`) and breaking non-empty `{L, L + 1}` block merging.
   - *Witness*: `Papers.arxiv_2512_03333.mergedBlockLen_one_witness` proves `Int.ceil (Real.log 1 / Real.log 2) = 0`, `Nat.clog 2 1 = 0`, and `mergedLen a b (Nat.clog 2 1) ⟨0, _⟩ = 0` for every `0 < a`.
   - *Repair*: Define `Papers.arxiv_2512_03333.mergedBlockLen r_max = max 1 (Nat.clog 2 r_max)` so `1 ≤ L` (`mergedBlockLen 1 = 1`) and `r_max^2 ≤ 4^L` hold uniformly across all `r_max ≥ 1` (`Papers.arxiv_2512_03333.sq_le_four_pow_mergedBlockLen`, `global_perturbation_prob`).

3. **Real-core MPO restriction excludes the paper's own packing states (`sn-article.tex:1097–1118`, MPO class definition)**
   - *Discrepancy*: The MPO core definition restricts MPO cores to `G_k ∈ ℝ^{r_{k-1} × 2 × 2 × r_k}`, whereas the single-qubit test states `σ(γ), ω(γ)` (`sn-article.tex:1217`) carry nonzero imaginary off-diagonal entries from Pauli `Y`.
   - *Witness*: `Papers.arxiv_2512_03333.qubitMinusX_not_mem_mpoClassReal` proves `qubitMinusX γ ∉ mpoClassReal 1 R 1` for every `R` and `0 < γ < 1`.
   - *Repair*: Formalize the complex-core MPO class `Papers.arxiv_2512_03333.mpoClass` (`HasMPORep` with cores over `ℂ`), showing `qubitMinusX γ, qubitPlusX γ ∈ mpoClass 1 r 1` (`Papers.arxiv_2512_03333.qubitMinusX_mem_mpoClass`, `qubitPlusX_mem_mpoClass`).

4. **Open norm interval `(0, 1)` in tensor-product closure excludes norm-`1` packing states (`sn-article.tex:1137, 1239–1242`, Lemma 3)**
   - *Discrepancy*: Requiring `C₁, C₂ ∈ (0, 1)` excludes `C = 1`, which is invoked in `sn-article.tex:1239–1242` (`‖σ(γ)‖_F = 1`) when embedding Varshamov–Gilbert product states into `M_n(r, 1)`.
   - *Witness*: `Papers.arxiv_2512_03333.qubitMinusX_not_mem_mpoClass_of_mem_Ioo` proves `qubitMinusX γ ∉ mpoClass 1 R C` for every `0 ≤ γ ≤ 1`, `R : ℕ`, and `C ∈ (0, 1)` (`Set.Ioo 0 1`), because `‖qubitMinusX γ‖ = 1 > C`.
   - *Repair*: Relax the hypotheses to `0 ≤ C₁, C₂` (`Papers.arxiv_2512_03333.mpoClass_kronecker`, instantiated cleanly at `C = 1` by `qubitMinusX_mem_mpoClass` and `piKronecker_oneQubit_mem_mpoClass`).

5. **Missing density-matrix hypothesis in universal TT rank bound (`sn-article.tex:1173`, Lemma 4)**
   - *Discrepancy*: Asserts `ρ ∈ M_m(2^m, ‖ρ‖_F)` for every `ρ ∈ ℂ^{2^m × 2^m}`, which fails whenever `ρ` is not a unit-trace positive semidefinite matrix.
   - *Witness*: `Papers.arxiv_2512_03333.zero_not_mem_mpoClass` proves `0 ∉ mpoClass m (2^m) ‖0‖`.
   - *Repair*: Require `ρ.IsDensityMatrix` (`Papers.arxiv_2512_03333.mem_mpoClass_two_pow`), proved constructively by an explicit `universalTT` decomposition of bond rank at most `min (4^c) (4^(m - c)) ≤ 2^m`.

## Source & Attribution

- **Title**: *Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State*
- **Author(s)**: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing Ying
- **Copyright**: Copyright © 2025 Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03333 (`arXiv:2512.03333v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- Every declaration across `Papers/arxiv_2512_03333.lean` and all 15 submodules depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical experiment plots and heuristic training runs in Sections 3 and 5 (`1D Heisenberg`, `1D TFIM`, `2D Heisenberg`) are empirical illustrations outside the formal theorem statements, while the MPS-MLE loss and one-site DMRG sweep algorithm (Algorithm 2) are fully formalized.
- Five minor mathematical discrepancies in `sn-article.tex` (each with a verified Lean counterexample theorem and adjusted formulation) are documented in [Formalization Notes](#formalization-notes). Discrete sampling uses the integer-batch convention `W : ℕ` (`[NeZero W]`, `2 * log(...) ≤ (W : ℝ)`) and `1 ≤ B`.

## Module Map & Result Correspondence

| Module | Source Reference (`sn-article.tex`) | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2512_03333.lean` | Umbrella export | Re-exports all 15 leaf modules |
| `PauliBasis.lean` | §2, Definition 1, Eq. (1) | `pauliAxis`, `scaledPauli`, `pauliString`, `coeffTensor`, `eq_sum_coeffTensor_smul_pauliString`, `frobeniusNorm_sq_eq_sum_sq_coeffTensor`, `frobeniusNorm_densityMatrix_le_one` |
| `PauliSubsystems.lean` | §2, §3.2, §4.1–§4.2 | `pauliLift`, `embedOn`, `prefixSites`, `suffixSites`, `embedOn_prefix_mul_pauliLift_mul_embedOn_suffix`, `eq_sum_trace_mul_piKronecker_scaledPauli` |
| `PauliDensityTT.lean` | Eq. (13) (L381–386) | `ketbra`, `mpsPairTT`, `exists_real_mps_mpsPairTT_nonreal`, `hermBasis`, `mpsRealTT`, `mpsRealTT_eval` |
| `ClassicalShadowProtocol.lean` | §2, §3.2, Eq. (14) | `singlePauliProj`, `pauliOutcomePMF`, `shadowSnapshot`, `shadowMean`, `integral_re_trace_mul_shadowSnapshot`, `integral_re_trace_mul_shadowMean` |
| `ShadowVariance.lean` | HKP Proposition 3 (`huang2020predicting`) | `shadowFrameMat1`, `shadowFrameMat`, `quadForm_shadowFrameMat_nonneg_and_le`, `variance_re_trace_mul_shadowSnapshot_embedOn_le` |
| `ClassicalShadow.lean` | Assumption 2, Proposition 3 (L556–666) | `HasLocalDecomp`, `shadowConst`, `measureReal_lt_abs_momObservableEst_sub_le`, `classical_shadow_accuracy` |
| `SketchAlgorithm.lean` | §2, §4.1–§4.2, §5, Algorithm 1, MPS-MLE NLL | `HasRealTTCoeff`, `SketchOps`, `IsLocalSketchOps`, `IsCanonicalSketchGauge`, `sketchZ`, `sketchB`, `sketch_accuracy`, `sketchTomographyTT`, `sketchTomographyState_eq_of_exact`, `mpsBornAmplitude`, `mpsNLL` |
| `LocalPerturbation.lean` | §4.3, Proposition 4, Lemma 1 (L674–745) | `least_squares_stability`, `localConstZ`, `localConstG`, `local_perturbation_bound`, `local_perturbation_prob`, `exists_local_perturbation_witness` |
| `TTPerturbation.lean` | §4.4, Lemma 2 (L752–940) | `ttFrobNorm`, `corePhysMat`, `ttCoreCondConst`, `tt_perturbation_bound`, `tt_perturbation_bound_mul`, `tt_perturbation_bound_of_rank_eq`, `exists_tt_perturbation_witness` |
| `BlockMergedTT.lean` | §4.4, merged-component perturbation bound (L942–1004) | `mergedBlockLen`, `mergedBlockLen_one_witness`, `exists_blockCounts_of_sq_lt`, `mergedTT`, `mergedTT_eval`, `frobenius_norm_corePhysMat_sub_mergeCore_le`, `global_component_perturbation_bound` |
| `GlobalPerturbation.lean` | §2, §4.4, Proposition 5, Proposition 1 (L184–187, L950–1027) | `global_perturbation_prob`, `global_perturbation_prob_of_sq_lt`, `global_perturbation_prob_of_rank_eq`, `informal_global_sample_complexity`, `informal_global_sample_complexity_total`, `exists_global_perturbation_witness` |
| `DMRGAlgorithm.lean` | §5, Algorithm 2 (L1029–1069) | `IsLeftIsoAt`, `IsRightIsoAt`, `IsMixedCanonicalAt`, `mpsNormalization_eq_core_normSq_of_mixedCanonical`, `mpsNLLCoreGrad`, `hasFDerivAt_mpsNLL_replaceSiteCore`, `dmrgCoreStep`, `dmrgSweepWithGauge`, `dmrgSweep`, `exists_dmrgCoreStep_strict_descent`, `exists_mixedCanonical_dmrg_witness_fin_two` |
| `MPOClass.lean` | §7, MPO class definition, Lemma 3, Lemma 4 (L1097–1181) | `mpoClassReal`, `mpoClass`, `qubitMinusX_not_mem_mpoClassReal`, `mpoClass_kronecker`, `qubitMinusX_not_mem_mpoClass_of_mem_Ioo`, `zero_not_mem_mpoClass`, `mem_mpoClass_two_pow` |
| `LowerBoundTools.lean` | §7, Theorem 7, Theorem 8 (L1184–1205, L1286–1291) | `varshamov_gilbert_binary`, `sum_abs_sub_ge_of_varshamov_gilbert`, `fano_method`, `exists_measureReal_ne_ge_fano`, `toReal_binaryKL_symm_le` |
| `LowerBound.lean` | §2, §7, Proposition 6, Proposition 2 (L195–198, L1120–1338) | `pauliOutcomeProb_piKronecker`, `lower_bound_formal_pointwise`, `lower_bound_formal_div_eight`, `lower_bound_formal`, `lower_bound_sample_complexity`, `lower_bound_nonvacuous` |
