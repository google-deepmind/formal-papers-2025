# Branching Strategies Based on Subgraph GNNs (`arXiv:2512.09355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and theorems in:

- **Title:** Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical Reality
- **Authors:** Junru Zhou, Yicheng Wang, Pan Li
- **Source:** `arXiv:2512.09355v1` (<https://arxiv.org/abs/2512.09355>), `main.tex` (Sections 2–3; Sections 4–5 contain empirical benchmarks and discussion)

All declarations live in `namespace Papers.arxiv_2512_09355` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Module Architecture

| Module | Summary |
| :--- | :--- |
| [`MILPDefs.lean`](Papers/arxiv_2512_09355/MILPDefs.lean) | Standard-form MILPs (`StandardMILP`), LP relaxations (`lpRelax`, `lpOptVal`, `milpOptVal`), up/down branching subproblems (`upBranchLP`, `downBranchLP`), branching bounds (`lemma_relax`, `lemma_branching_milp_le`, `lemma_lp_le_branching`), and strong branching gains/scores (`sbGainPlus`, `sbGainMinus`, `sbScore`, `sbWeightedMinMaxScore`, `sbProductScore`). |
| [`ArchitectureDefs.lean`](Papers/arxiv_2512_09355/ArchitectureDefs.lean) | Bipartite MILP graph encodings (`varFeatureEncode`, `varFeatureVec`, `consFeatureVec`, `varNeighbors`, `consNeighbors`) and ReLU-MLP bipartite GNN architectures (`BipartiteSubgraphGNN`, `BipartiteMPNN`, `BipartiteTwoFGNN`, `ModifiedSubgraphGNN`). |
| [`BipartiteWL.lean`](Papers/arxiv_2512_09355/BipartiteWL.lean) | Unanchored and variable-anchored weighted bipartite 1-WL colorings (`BipartiteColor`, `AnchoredBipartiteColor`) and stabilization bounds. |
| [`EquitableLP.lean`](Papers/arxiv_2512_09355/EquitableLP.lean) | Canonical minimum-$\ell_2$-norm LP optimal solutions (`minNormOptSol`) via Hilbert projection, equitable partition averaging, and 1-WL invariance of LP values, canonical solutions, and strong branching scores (`sbScore_eq_of_anchoredWL_eq`). |
| [`WLRealization.lean`](Papers/arxiv_2512_09355/WLRealization.lean) | Exact realization of unanchored bipartite 1-WL functions on finite MILP datasets by 1D-hidden-dimension ReLU `BipartiteMPNN`s. |
| [`AnchoredWLRealization.lean`](Papers/arxiv_2512_09355/AnchoredWLRealization.lean) | Exact realization of variable-anchored bipartite 1-WL functions on finite MILP datasets by 1D-hidden-dimension ReLU `BipartiteSubgraphGNN`s. |
| [`PolyMultiset.lean`](Papers/arxiv_2512_09355/PolyMultiset.lean) | Symmetric-polynomial multiset encodings (`monomLift`) and continuous injective polynomial bipartite MPNNs (`polyBipartiteMPNN`). |
| [`MPNNApproximation.lean`](Papers/arxiv_2512_09355/MPNNApproximation.lean) | Canonical Polish/Borel space on `StandardMILP`, LP objective and canonical solution approximation across heterogeneous dimensions (`thm_obj`, `thm_sol_finite`, `thm_sol_measurable`, `thm_sol_measurable_fixed`), and asymmetric selector counterexample (`not_thm_sol_asymmetric_selector`). |
| [`MPNNCounterexamples.lean`](Papers/arxiv_2512_09355/MPNNCounterexamples.lean) | Necessity counterexamples for omitted hypotheses of Theorem 3 (`not_exists_isLPOptimal_infeasible`, `not_exists_isLPOptimal_unbounded`, `not_thm_sol_infinite_measure`) and joint non-vacuity witness (`thm_obj_and_sol_nonvacuity_witness`). |
| [`SubgraphGNN.lean`](Papers/arxiv_2512_09355/SubgraphGNN.lean) | Global bridging theorem (`lemma_bridging`), ReLU-MLP counterexample (`not_lemma_bridging_relu_mlp`) and finite-dataset ReLU-MLP repair (`lemma_bridging_finite_dataset`), asymmetric LP solution counterexample (`not_thm_main_asymmetric_xStar`), main strong branching theorems (`thm_main`, `thm_main_of_unique_lp_opt`), and non-vacuity witness (`thm_main_nonvacuity_witness`). |

## Source Correspondence

| Paper Item (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2512_09355.*`) |
| :--- | :--- |
| Definition 1 (Equation (1), `main.tex:101-115`) | `StandardMILP`, `StandardMILP.IsMILPFeasible`, `StandardMILP.milpFeasibleSet`, `StandardMILP.milpOptVal` |
| Definition 2 (Equation (2), `main.tex:121-132`) | `StandardMILP.lpRelax`, `StandardMILP.IsLPFeasible`, `StandardMILP.lpFeasibleSet`, `StandardMILP.lpOptVal` |
| Lemma 1 (`main.tex:137-139`) | `lemma_relax` |
| Definition 3 (Equations (3)–(4), `main.tex:148-169`) | `StandardMILP.upBranchLP`, `StandardMILP.downBranchLP` |
| Lemma 2 (`main.tex:175-177`) | `lemma_branching_milp_le` |
| Lemma 3 (`main.tex:179-181`) | `lemma_lp_le_branching` |
| Definition 4 (Equation (5), `main.tex:200-214`) | `StandardMILP.HasFiniteStrongBranchingGains`, `StandardMILP.sbGainPlus`, `StandardMILP.sbGainMinus`, `StandardMILP.sbScore`, `sbWeightedMinMaxScore`, `sbProductScore` |
| Definition 5 (`main.tex:227-236`) | `varFeatureEncode`, `varFeatureVec`, `consFeatureVec`, `StandardMILP.varNeighbors`, `StandardMILP.consNeighbors` |
| Definition 6 (`main.tex:247-267`) | `BipartiteSubgraphGNN`, `BipartiteSubgraphGNN.layerStates`, `BipartiteSubgraphGNN.eval`, `BipartiteSubgraphGNN.IsMLP` |
| Definition 7 (`main.tex:271-290`) | `BipartiteMPNN`, `BipartiteMPNN.layerStates`, `BipartiteMPNN.eval`, `BipartiteMPNN.IsMLP` |
| Definition 8 (`main.tex:292-311`) | `BipartiteTwoFGNN`, `BipartiteTwoFGNN.layerStates`, `BipartiteTwoFGNN.eval`, `BipartiteTwoFGNN.IsMLP` |
| Theorem 1 (`main.tex:321-327`) | `thm_main`, `thm_main_of_unique_lp_opt` (with counterexample `not_thm_main_asymmetric_xStar` and witness `thm_main_nonvacuity_witness`) |
| Lemma 4 (`main.tex:331-333`) | `ModifiedSubgraphGNN`, `lemma_bridging`, `lemma_bridging_finite_dataset` (with global ReLU-MLP counterexample `not_lemma_bridging_relu_mlp`) |
| Theorem 2 (`main.tex:357-363`) | `thm_obj`, `thm_obj_general` |
| Theorem 3 (`main.tex:365-374`) | `thm_sol_measurable`, `thm_sol_measurable_general`, `thm_sol_measurable_fixed`, `thm_sol_finite`, `thm_sol_finite_general` (with counterexamples `not_thm_sol_asymmetric_selector`, `not_thm_sol_infinite_measure`, `not_exists_isLPOptimal_infeasible`, `not_exists_isLPOptimal_unbounded` and witness `thm_obj_and_sol_nonvacuity_witness`) |

## Formalization Notes

1. **Global vs. ReLU-MLP bridging (Lemma 4, `main.tex:331-353`, `arXiv:2512.09355v1`):**
   Lemma 4 in `main.tex:331-333` asserts that any `ModifiedSubgraphGNN` (which supplies a preprocessing MPNN output $\tilde{y}_{j'}$ in place of $F_{j'}$ inside $q^0$) computes the exact same function as some `BipartiteSubgraphGNN` (Definition 6, `main.tex:247-267`, general learnable functions). For unrestricted `BipartiteSubgraphGNN`s across all MILP dimensions `(m, n)`, global exact equality holds literally (`Papers.arxiv_2512_09355.lemma_bridging`) with 1D hidden layers (`dV = dW = mV = mW = 1`). When the update and readout functions are further restricted to fixed-depth ReLU MLPs (`IsMLP`) over MILPs of unbounded size, global function equality fails (`Papers.arxiv_2512_09355.not_lemma_bridging_relu_mlp`): any fixed-depth ReLU MLP is eventually affine along rays (`Papers.arxiv_2512_09355.exists_affine_ray_relu_ann`), whereas a `ModifiedSubgraphGNN` can apply a nonlinear ReLU activation to a global sum over variables (and moreover the global-aggregation simulation in `main.tex:351` requires multiplying $\tilde{y}_j$ by $1_{j=j'}$ before summing over $j \in W$). On any finite dataset `D` of MILPs, however, variable-anchored 1-WL realization yields a 1D-hidden-dimension ReLU `BipartiteSubgraphGNN` matching any `ModifiedSubgraphGNN` identically (`Papers.arxiv_2512_09355.lemma_bridging_finite_dataset`), which is all that Theorem 1 uses.

2. **Canonical LP optimal solution selector, finite-measure, and heterogeneous-dimension measurability (Theorem 3, `main.tex:365-374`, `arXiv:2512.09355v1`):**
   When an LP relaxation admits multiple optimal solutions, an arbitrary non-equivariant selector $\Phi_{\text{sol}}(G)$ cannot be approximated by permutation-equivariant `BipartiteMPNN`s (`Papers.arxiv_2512_09355.not_thm_sol_asymmetric_selector`). Equipping each feasible bounded LP with its unique minimum-$\ell_2$-norm optimal solution `Papers.arxiv_2512_09355.minNormOptSol` restores bipartite 1-WL invariance (`Papers.arxiv_2512_09355.minNormOptSol_eq_of_bipartiteWL_eq`). Furthermore, on measurable sets $\mathcal{D}$ of infinite measure, any fixed-depth ReLU `BipartiteMPNN` grows at most linearly in node features while `minNormOptSol` can grow quadratically (`Papers.arxiv_2512_09355.not_thm_sol_infinite_measure`), and infeasible or unbounded LPs admit no LP optimum (`Papers.arxiv_2512_09355.not_exists_isLPOptimal_infeasible`, `Papers.arxiv_2512_09355.not_exists_isLPOptimal_unbounded`). Under finite Borel measure $\mu(\mathcal{D}) < \infty$ and finite LP optimal values over heterogeneous-dimension instances `Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2`, we prove `Papers.arxiv_2512_09355.thm_sol_measurable` (and `thm_sol_measurable_general` without assuming `r = 0`), with the fixed-dimension statement `Papers.arxiv_2512_09355.thm_sol_measurable_fixed` as a corollary, alongside `Papers.arxiv_2512_09355.thm_sol_finite` for arbitrary finite datasets.

3. **Canonical LP optimum for strong branching gains (Theorem 1, `main.tex:321-327`, `arXiv:2512.09355v1`):**
   Because the bipartite graph representation $G = (V, W, \bm{A}, F_V, F_W)$ does not encode a choice of LP relaxation optimum $\bm{x}^*$ when the LP optimum is non-unique, evaluating branching gains $\Delta_j^+, \Delta_j^-$ at an arbitrary asymmetric LP optimal solution $\bm{x}^*$ yields unequal strong branching scores on graph-symmetric variables, which no `BipartiteSubgraphGNN` can separate (`Papers.arxiv_2512_09355.not_thm_main_asymmetric_xStar`). Evaluating branching gains around the canonical permutation-equivariant minimum-$\ell_2$-norm LP optimal solution `Papers.arxiv_2512_09355.minNormOptSol` yields `Papers.arxiv_2512_09355.thm_main` (together with `Papers.arxiv_2512_09355.thm_main_of_unique_lp_opt` for arbitrary `xStar` whenever the LP optimum is unique), unconditionally inhabited on the $2 \times 2$ MILP instance `Papers.arxiv_2512_09355.thm_main_nonvacuity_witness`.

## Source & Attribution

- **Source work:** *Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical Reality*
- **Authors:** Junru Zhou, Yicheng Wang, Pan Li
- **Copyright:** Copyright © 2025 the author(s)
- **arXiv:** `arXiv:2512.09355v1` (<https://arxiv.org/abs/2512.09355>)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (full legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** In accordance with Section 5 of the CC BY 4.0 license, the original work and this formalization are provided "as-is" without warranties of any kind, whether express, implied, statutory, or otherwise.
- **Modifications & Non-Endorsement:** This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement of this adaptation by the original authors is implied.
