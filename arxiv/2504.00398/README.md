# Robust Completion for Rank-1 Tensors with Noises (`arXiv:2504.00398v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and exact algebraic examples in
Jiawang Nie, Xindong Tang, and Jinling Zhou, *Robust Completion for Rank-1 Tensors with Noises*
(`arXiv:2504.00398v2`, DOI `10.1007/s10915-026-03306-8`), verified under standard Lean axioms.

## Formalization Notes

All line and label references below refer to `TCRoubst_arXiv_2nd.tex` for
Jiawang Nie, Xindong Tang, and Jinling Zhou, *Robust Completion for Rank-1 Tensors with Noises*
(`arXiv:2504.00398v2`, DOI `10.1007/s10915-026-03306-8`).

1. **Sphere restriction on common-zero uniqueness (Theorems 3.1 and 3.5,
   `TCRoubst_arXiv_2nd.tex` lines 990 and 1314)**:
   - *Source statement*: Both theorems assume that $(\pm \hat{a}, \pm \hat{b})$ are the only
     common zeros of $\hat{\Psi}$ without explicitly restricting $(a, b)$ to the unit sphere
     product $S = \{(a, b) : \|a\| = \|b\| = 1\}$.
   - *Discrepancy*: Because every polynomial $\hat{\psi}_{s,t,k}(a, b)$ in $\hat{\Psi}$ is the
     square of a bilinear form in $(a, b)$, $(0, 0)$ (and more generally
     $(\alpha \hat{a}, \beta \hat{b})$ for arbitrary scalars $\alpha, \beta \in \mathbb{R}$) is
     always a common zero outside $\{(\pm \hat{a}, \pm \hat{b})\}$, making the literal unrestricted
     condition impossible whenever $\|\hat{a}\| = \|\hat{b}\| = 1$. In the proof of Theorem 3.1,
     uniqueness is used on $S = \{(a, b) : \|a\| = \|b\| = 1\}$.
   - *Counterexample & formalization*: `not_isUnrestrictedUniqueCommonZeroPhi` in
     [Basic.lean](Papers/arxiv_2504_00398/Basic.lean) proves
     `¬ IsUnrestrictedUniqueCommonZeroPhi Ω 𝒜 aHat bHat` whenever `‖aHat‖ = 1`. The
     sphere-restricted predicate `IsUniqueCommonZeroPhiOnSphere` is used in
     `exists_norm_kronOuterVec_sub_le` and `exists_norm_rankOneTensor_sub_le` in
     [Stability.lean](Papers/arxiv_2504_00398/Stability.lean).

2. **Block-column index in the rank-1 factor extraction formula (Eq. (4.7),
   `TCRoubst_arXiv_2nd.tex` line 1630)**:
   - *Source statement*: Given $(i^*, j^*)$ such that $B_{i^* i^*} \neq 0$ and the $j^*$-th column
     of $B_{i^* i^*}$ is nonzero, line 1630 defines
     $\tilde{a} = ((B_{1 1})_{j^* j^*}, \ldots, (B_{n_1 1})_{j^* j^*})$ using block column $1$
     rather than block column $i^*$, and sets $a^* = \tilde{a} / \|\tilde{a}\|$.
   - *Discrepancy*: Whenever $a^*_1 = 0$ (so $B_{1 1} = 0$ and $i^* > 1$), the entire first block
     column $(B_{1 1}, \ldots, B_{n_1 1})^T$ is identically zero, producing $\tilde{a} = 0$ and
     failing to satisfy $G[y^*] = (a^* {a^*}^T) \otimes (b^* {b^*}^T)$ with $\|a^*\| = 1$.
     Selecting block column $i^*$, namely $\tilde{a}_i = (B_{i i^*})_{j^* j^*}$ and
     $\tilde{b}_k = (B_{i^* i^*})_{k j^*}$, works uniformly for every nonzero diagonal pivot
     $(B_{i^* i^*})_{j^* j^*} \neq 0$.
   - *Counterexample & formalization*: `counterexample_first_block_column_extraction_fails` in
     [Relaxation.lean](Papers/arxiv_2504_00398/Relaxation.lean) constructs $n_1 = n_2 = 2$,
     $a_0 = (0, 1)$, $b_0 = (1, 0)$, and $y = \mathrm{biquadMomentVec}\ a_0\ b_0$, showing
     $G[y] \succeq 0$, $\mathrm{rank}\, G[y] = 1$, $\mathrm{trace}\, G[y] = 1$,
     $(B_{0 0})_{0 0} = 0$, $(B_{1 0})_{0 0} = 1 \neq 0$, and that the literal first-block-column
     formula produces $a^* = 0$, whereas `extractRankOnePivot` (`extractRankOnePivot_spec`)
     recovers $(a_0, b_0)$.

3. **Global minimizer pair in Example 5.5 (`TCRoubst_arXiv_2nd.tex` line 2021)**:
   - *Source statement*: States that the minimum value $f^* = 1$ of problem (3.6) for the
     $3 \times 3 \times 7$ Choi tensor is achieved at $a = b = (1, 0, 0)$.
   - *Discrepancy*: For Choi's biquadratic form $h(a, b)$, $h((1, 0, 0), (1, 0, 0)) = 1$, so
     $f((1, 0, 0), (1, 0, 0)) = \|(1, 0, 0) \otimes (1, 0, 0)\|^2 + h((1, 0, 0), (1, 0, 0)) = 2$.
     The global minimum $f^* = 1$ on $S$ is achieved at $a = (1, 0, 0)$ and $b = (0, 0, 1)$ (and
     cyclic coordinate shifts), where $h((1, 0, 0), (0, 0, 1)) = 0$.
   - *Counterexample & formalization*: `example_choi_tensor_strict_gap` in
     [Examples.lean](Papers/arxiv_2504_00398/Examples.lean) proves both
     `biquadObj choiOmega choiTensor e₀ e₀ = 2` and
     `IsBiquadMinimizer choiOmega choiTensor e₀ e₂` with `biquadOptVal choiOmega choiTensor = 1`.

4. **Retrieved vector $c^{(4)}$ in Example 5.5 (`TCRoubst_arXiv_2nd.tex` line 2071)**:
   - *Source statement*: Displays $c^{(4)} = (14.0396, 10.4821, 3.5440, 17.4921) \in \mathbb{R}^4$
     at $(a^{(4)}, b^{(4)}) = ((1, 0, 0), (1, 0, 0))$ for the $3 \times 3 \times 7$ tensor.
   - *Discrepancy*: Here $n_3 = 7$ and the observed entries at $(i, j) = (1, 1)$ are
     $\mathcal{A}_{111} = \mathcal{A}_{115} = \mathcal{A}_{116} = \mathcal{A}_{117} = 1$ and
     $\mathcal{A}_{112} = \mathcal{A}_{113} = \mathcal{A}_{114} = \sqrt{3}$, so the unique
     least-squares vector in $\mathbb{R}^7$ is $c^{(4)} = (1, \sqrt{3}, \sqrt{3}, \sqrt{3}, 1, 1, 1)$
     (line 2071 repeats the 4-vector from Example 5.3), yielding
     $\mathrm{err\text{-}abs} = \sqrt{2}$ and $\mathrm{err\text{-}rel} = \sqrt{2}/\sqrt{15}$.
   - *Counterexample & formalization*: `example_choi_tensor_strict_gap` in
     [Examples.lean](Papers/arxiv_2504_00398/Examples.lean) proves
     `leastSquaresC choiOmega choiTensor e₀ e₀ = choiRetrievedC`,
     `absCompletionError choiOmega choiTensor e₀ e₀ choiRetrievedC = √2`, and
     `relCompletionError choiOmega choiTensor e₀ e₀ choiRetrievedC = √2 / √15`.

## Source & Attribution

- **Title**: *Robust Completion for Rank-$1$ Tensors with Noises*
- **Author(s)**: Jiawang Nie, Xindong Tang, Jinling Zhou
- **Copyright**: Copyright © 2025 Jiawang Nie, Xindong Tang, Jinling Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00398v2 (`arXiv:2504.00398v2`); DOI: https://doi.org/10.1007/s10915-026-03306-8; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable mathematical definition, proposition, theorem, algorithm, and exact algebraic
  example in `TCRoubst_arXiv_2nd.tex` (`arXiv:2504.00398v2`) is proved in Lean 4 under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- Reusable conic optimization and rank-one Kronecker factorization foundations are developed in
  `PaperLib.Optimization.Conic.SeparableMatrix` and
  `PaperLib.Optimization.Conic.SeparableExtraction` (both verified under standard Lean axioms).
- Empirical MATLAB/SDPNAL+ benchmark tables in Section 5 (Examples 5.1–5.3 and 5.6–5.8, reporting
  solver timings and Monte Carlo summary percentages over random Gaussian draws) are numerical
  simulations rather than mathematical theorems and are not formalized.
- Four minor mathematical discrepancies in `TCRoubst_arXiv_2nd.tex` are documented with compiling
  Lean counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2504_00398.lean](Papers/arxiv_2504_00398/): Root umbrella exporting the
  formalization.
- [Basic.lean](Papers/arxiv_2504_00398/Basic.lean): Euclidean cubic tensors (`CubicTensor`,
  `rankOneTensor`), partial-observation norms (`restrictTensor`, `tensorNormOn`, `slicePairs`,
  `sliceOrderedPairs`), biquadratic objective (`phiVal`, `biquadObjMatrix`, `biquadObj`),
  unit-sphere minimizers (`unitSphereProd`, `IsBiquadMinimizer`, `exists_isBiquadMinimizer`), and
  common zeros of $\Phi$ (`FourSignOrbit`, `IsCommonZeroPhi`, `IsUniqueCommonZeroPhiOnSphere`,
  `not_isUnrestrictedUniqueCommonZeroPhi`).
- [Retrieval.lean](Papers/arxiv_2504_00398/Retrieval.lean): Hessian `H(aHat, bHat)` (`hessianMat`),
  augmented Jacobian `Z = [Ẑ ; D̂]` (`zMatrix`, `HasFullRankZ`), singular and nonsingular pairs
  (`IsSingularPair`, `IsNonsingularPair`), closed-form least-squares retrieval (`leastSquaresC`,
  `leastSquaresC_isUniqueMinimizer_of_isNonsingularPair`), Algorithm 3.6 (`algR1TC`,
  `algR1TC_sound`, `algR1TC_exact_of_rankOneTensor`), and biquadratic objective coefficients
  (`biquadObjCoeff`).
- [KKT.lean](Papers/arxiv_2504_00398/KKT.lean): Partial gradients (`gradAF`, `gradBF`), KKT
  stationarity-feasibility map (`kktMap`, `kktMultipliers`), smoothness (`contDiff_kktMap`),
  necessary KKT optimality (`kktMap_eq_zero_of_isBiquadMinimizer`), and state Jacobian
  invertibility (`kktStateJacobian_injective`).
- [Stability.lean](Papers/arxiv_2504_00398/Stability.lean): Theorem 3.1
  (`exists_norm_kronOuterVec_sub_le`), Example 3.3 (`example_singular_minimizer_large_error`), and
  Theorem 3.5 (`exists_norm_rankOneTensor_sub_le`).
- [Relaxation.lean](Papers/arxiv_2504_00398/Relaxation.lean): Proposition 2.1
  (`exists_unit_factors_of_biquadGram_rank_eq_one`), constructive pivot extraction
  (`extractRankOnePivot`, `extractRankOnePivot_spec`,
  `counterexample_first_block_column_extraction_fails`), Proposition 4.1
  (`biquad_relaxation_duality_and_bound`), Theorem 4.3
  (`forall_isBiquadMinimizer_of_isBiquadSeparable`,
  `extractRankOnePivot_isBiquadMinimizer_of_rank_eq_one`), non-separable spectral candidate
  extraction (`spectralCandidatePair`, `selectBestCompletion`), and Algorithm 4.4 (`algMoment`,
  `algMoment_exact_of_rank_one_or_separable`, `algMomentSolve`).
- [Examples.lean](Papers/arxiv_2504_00398/Examples.lean): Completion quality metrics
  (`observationDensity`, `absCompletionError`, `relCompletionError`, `errorRatio`), Example 5.4
  (`example_two_separable_exact_completions`), Example 5.5 (`example_choi_tensor_strict_gap`), and
  a `2 × 2 × 2` intended-domain joint satisfiability witness
  (`exists_joint_satisfiability_witness_theorems`).
