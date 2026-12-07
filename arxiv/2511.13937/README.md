# Complex-Weighted Convolutional Networks: Provable Expressiveness via Complex Diffusion (`arXiv:2511.13937v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical definitions, propositions, and main theorems of
*Complex-Weighted Convolutional Networks: Provable Expressiveness via Complex Diffusion*
(`arXiv:2511.13937v1`), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Non-orthogonality condition on initial node features in Theorem 1 (Section 3, `main.tex:164-166`)**:
   - **Source statement**: Theorem 1 asserts that for a partition `{V_i}_{i=1}^{l_p}`, there exists a complex-weighted graph `G'` such that *"starting from any initial features `x(0) = (x_i(0))`, in the steady state of a complex random walk, the features of the nodes belonging to a subset `V_l` have the same phase, and this phase is different for each subset."*
   - **Note**: When `∑_k x_k(0) exp(i θ_{1,σ(k)}) q_k = 0`—in particular when `x(0) = 0`—the steady-state vector vanishes identically (`x̂_j = 0` for all `j`), so all subsets collapse to `0 ∈ ℂ` rather than having distinct phases when `l_p ≥ 2`.
   - **Counterexample and formalization**: `counterexample_zero_initial_not_phase_separated` in `Papers/arxiv_2511_13937/ExpressivePower.lean` verifies `x̂ 0 = x̂ 1 = 0` on `Fin 2` (`l_p = 2`) for `x(0) = 0`. `exists_complexWeightedGraph_steadyState_phase_separation` formalizes the sharp statement under the non-vanishing projection condition `∑_k x_k(0) exp(i θ_{1,σ(k)}) q_k ≠ 0` (alongside the standing connectivity assumption from `main.tex:136`).

2. **Degree factor and gauge conjugation in Proposition 3, Eq. (10) (Appendix A.1, `main.tex:477`)**:
   - **Source statement**: For a balanced, non-bipartite complex-weighted graph, Eq. (10) writes the steady state as `x̂_j = exp(i θ_{1,σ(j)}) (x(0)^T \tilde{1}_1 d_j) / (2m)` with `S = diag(exp(i θ_{1,σ(i)}))`.
   - **Note**: Under the paper's column-vector dynamics `X(t+1) = P X(t)` with `P = Q⁻¹ W` (`main.tex:144, 156`) and edge phase orientation `W_{uv} = |W_{uv}| exp(i (θ_{1,σ(v)} - θ_{1,σ(u)}))` (`main.tex:439-448`), one has `P = S^* M S` where `M_{jk} = |W_{jk}| / d_j` is row-stochastic and `(M^t)_{jk} → d_k / (2m)` independently of `j`. Consequently, the steady state of `P^t x(0)` is `x̂_j = exp(-i θ_{1,σ(j)}) (∑_k x_k(0) exp(i θ_{1,σ(k)}) d_k) / (2m)`, with `d_k` inside the sum over `k` rather than `d_j` outside (which corresponds to row-vector walks `p(t+1) = p(t) P`) and conjugated diagonal gauge `S^*`.
   - **Counterexample and formalization**: `counterexample_row_vs_col_steadystate` in `Papers/arxiv_2511_13937/ExpressivePower.lean` verifies on `Fin 2` with `W = !![1, 1; 1, 0]` (`d_0 = 2`, `d_1 = 1`, `2m = 3`) and `x(0) = ![3, 0]` that `x̂_1 = 2` whereas `(∑_k x_k(0)) d_1 / (2m) = 1`. `tendsto_complexRandomWalk_discrete` and `tendsto_complexRandomWalk_continuous` in `Papers/arxiv_2511_13937/RandomWalkConvergence.lean` prove convergence to the exact column-vector steady state.

3. **Concatenation order in the `i > j` branch of Eq. (9) (Section 4.2, `main.tex:210-214`)**:
   - **Source statement**: Line `205` requires `Φ(x_i, x_j) = Φ(x_j, x_i)^*` so that `W` is Hermitian, while line `212` defines `Φ(x_i, x_j) = \overline{\tilde{σ}(V [x_i || x_j])}` for `(v_i, v_j) ∈ E` and `i > j`.
   - **Note**: Using `[x_i || x_j]` in both branches fails Hermitian symmetry whenever `i ≠ j` and the network output at `[x_i || x_j]` differs from its output at `[x_j || x_i]`, whereas evaluating at `[x_j || x_i]` in the `i > j` branch guarantees `Φ(x_i, x_j) = Φ(x_j, x_i)^*` for arbitrary network parameters.
   - **Counterexample and formalization**: `counterexample_raw_phi_not_hermitian` in `Papers/arxiv_2511_13937/CWCNUniversality.lean` exhibits a 2-node witness where `edgeWeightPredictorRaw` is non-Hermitian; `edgeWeightPredictor_hermitian` proves unconditional Hermitian symmetry for the symmetrized predictor, and Proposition 1 is proved for both variants (`exists_mlp_approx_hermitian_weights` and `exists_mlp_approx_hermitian_weights_raw`).

## Source & Attribution

- **Title**: *Complex-Weighted Convolutional Networks: Provable Expressiveness via Complex Diffusion*
- **Author(s)**: Cristina López Amado, Tassilo Schwarz, Yu Tian, Renaud Lambiotte
- **Copyright**: Copyright © 2025 Cristina López Amado, Tassilo Schwarz, Yu Tian, Renaud Lambiotte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13937 (`arXiv:2511.13937v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Proved under standard Lean axioms**: All definitions, propositions, and theorems in Sections 2–4 and Appendices A–B of `arXiv:2511.13937v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib and existing Perron–Frobenius and universal-approximation results in `PaperLib`, with concrete non-degenerate joint-hypothesis witness theorems on 3-node graphs (`triangleBalancedExample_spec`, `witness_steadyState_phase_separation_and_linear_separability`, `witness_mlp_approx_hermitian_weights`).
- **Statement clarifications**: Three minor discrepancies in the source preprint statements are documented with compiling counterexamples in `## Formalization Notes` (the non-orthogonality condition on initial features in Theorem 1, the degree placement and gauge conjugation for column-vector walks in Proposition 3, and the argument order in the `i > j` branch of Eq. (9)).
- **Empirical sections**: Section 5 and Appendices C–D report experimental benchmarks and training hyperparameters on synthetic and real-world node-classification datasets rather than mathematical theorems, and are outside the scope of the Lean formalization.

## Module Map

- `Papers/arxiv_2511_13937.lean`: Root umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2511_13937/Defs.lean`: Hermitian complex-weighted graphs (`ComplexWeightedGraph`), principal phase `edgePhase`, degree/transition/random-walk Laplacian matrices (`degreeMatrix`, `transitionMatrix`, `rwLaplacian`), continuous and discrete complex random walks (`IsComplexRandomWalkPDE`, `complexRandomWalkSol`, `complexRandomWalkStep`), path phases (`walkRawPhase`, `walkPhase`), structural balance (`IsStructurallyBalanced`, `IsBalancedPartition`), CWCN layer dynamics (`cwcnDiffusionODE`, `cwcnLayerStep`), edge-weight neural predictors (`edgeWeightPredictor`, `edgeWeightPredictorRaw`), and the 3-node non-real balanced graph `triangleBalancedExample`.
- `Papers/arxiv_2511_13937/BalancedGraphs.lean`: Walk-reversal invariance (`walkPhase_reverse_eq_zero_iff`), partition characterization of structural balance (`isStructurallyBalanced_iff_exists_balancedPartition`, Proposition 2), gauge potentials (`exists_gauge_potential_of_isStructurallyBalanced`, `exists_partition_gauge_of_isBalancedPartition`), triangle symmetric-difference basis (`triangle_phase_sum_eq_zero_of_star_basis`), cycle chord induction (`cycle_phase_sum_eq_zero_of_triangles`), existence of partition-separating balanced complex weights (`exists_balanced_complexWeightedGraph_of_partition`, `partitionBalancedGraph_selfLoops_spec`, Proposition 4), and joint non-degenerate witness `triangleBalancedExample_spec`.
- `Papers/arxiv_2511_13937/RandomWalkConvergence.lean`: Unitary diagonal gauge conjugation (`transitionMatrix_eq_gauge_conj`, `transitionMatrix_pow_eq_gauge_conj`, `exp_neg_smul_rwLaplacian_eq_gauge_conj`), primitivity of the real magnitude transition matrix (`isPrimitive_magTransitionMatrix`), Perron–Frobenius convergence, and discrete and continuous steady-state limits (`tendsto_complexRandomWalk_discrete`, `tendsto_complexRandomWalk_continuous`, `tendsto_complexRandomWalk_discrete_of_isBalancedPartition`, `tendsto_complexRandomWalk_continuous_of_isBalancedPartition`, Proposition 3).
- `Papers/arxiv_2511_13937/ExpressivePower.lean`: Main steady-state phase-separation theorem (`exists_complexWeightedGraph_steadyState_phase_separation`, Theorem 1), geometric linear separability in `ℂ ≅ ℝ²` (`exists_complexWeightedGraph_linear_separability`), joint 3-node witness (`witness_steadyState_phase_separation_and_linear_separability`), and counterexamples (`counterexample_zero_initial_not_phase_separated`, `counterexample_zero_initial_not_phase_separated_connected`, `counterexample_row_vs_col_steadystate`).
- `Papers/arxiv_2511_13937/CWCNUniversality.lean`: Exact specialization of CWCN dynamics to complex random walks (`cwcnDiffusionODE_spec_id`, `cwcnLayerStep_spec_id`), smooth bump-function extension on finite sets (`exists_contDiff_extend_of_finite`), universal approximation of Hermitian edge-weight matrices by MLPs (`exists_mlp_approx_hermitian_weights`, `exists_tanh_mlp_approx_hermitian_weights`, `witness_mlp_approx_hermitian_weights`, Proposition 1), and non-Hermitian counterexample for Eq. (9) (`counterexample_raw_phi_not_hermitian`).
- `## Formalization Notes`: Formalization notes and counterexamples for the three source statement discrepancies.
