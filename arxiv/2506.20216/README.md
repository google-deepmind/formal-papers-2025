# Speed-Aware Network Design: A Parametric Optimization Approach (`arXiv:2506.20216v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, propositions, parametric mixed-integer
linear programming (MILP) reformulation, sampling approximation strategy, and illustrative network
benchmarks from `arXiv:2506.20216v1`.

## Formalization Notes

The notes below record statement discrepancies noticed while formalizing the compiled LaTeX source of
Ugo Rosolia, Marc Bataillou Almagro, George Iosifidis, Martin Gross, and Georgios Paschos,
*Speed-Aware Network Design: A Parametric Optimization Approach* (`arXiv:2506.20216v1`,
`https://arxiv.org/abs/2506.20216`).

### 1. Overlap Between $\mathcal{H}_1$ and $\mathcal{H}_3$ in Algorithm 1 (`sec4-solution.tex`, Section 4.3)

- **Source location (`arXiv:2506.20216v1`)**: `sec4-solution.tex`, Section 4.3,
  lines 111–139 and Algorithm 1 (`\label{algo:unique_item_app}`, lines 141–163).
- **Source statement**: After partitioning the heuristic assignments into four families
  $\mathcal{H}_0$ ($2^\kappa$ vectors), $\mathcal{H}_1$ ($n_O - \kappa$ vectors), $\mathcal{H}_2$
  ($n_O - \kappa$ vectors), and $\mathcal{H}_3$ ($n_O - \kappa$ vectors) and collecting their
  elements into the subset $\tilde{\mathcal{Z}}_d \subseteq \mathcal{Z}_d$, Section 4.3 (line 118)
  writes that the number of vectors in $\tilde{\mathcal{Z}}_d$ is reduced from $2^{n_O}$ down to
  $2^\kappa + 3(n_O - \kappa)$.
- **Formalization note**: The quantity $2^\kappa + 3(n_O - \kappa)$ is the exact sum of the four
  individual family cardinalities
  $|\mathcal{H}_0| + |\mathcal{H}_1| + |\mathcal{H}_2| + |\mathcal{H}_3|$ for every
  $\kappa \le n_O$ (`Papers.arxiv_2506_20216.sum_card_heuristics`) and therefore a valid upper
  bound on $|\tilde{\mathcal{Z}}_d|$ (`Papers.arxiv_2506_20216.card_approxVertexSet_le`).
  However, whenever $\kappa < n_O$, the $(\kappa + 1)$-prefix assignment $\mathbf{1}_{\mathcal{T}_d(\kappa + 1)}$
  belongs simultaneously to $\mathcal{H}_1$ (by selecting $\tilde{o}$ to be the $(\kappa + 1)$-st
  ranked origin outside $\mathcal{T}_d(\kappa)$) and to $\mathcal{H}_3$ (at $i = \kappa + 1$), as
  also visible in the paper's illustrative example for $\kappa = 2, n_O = 5$ where
  $\tilde{\mathbf{z}}_d^5 = \tilde{\mathbf{z}}_d^{11} = [1, 1, 1, 0, 0]^\top$ (`sec4-solution.tex`,
  lines 127 and 137). Consequently, for $1 \le \kappa < n_O$, the union set
  $\tilde{\mathcal{Z}}_d = \mathcal{H}_0 \cup \mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$
  has exact cardinality $2^\kappa + 3(n_O - \kappa) - 1$ (and for $\kappa = 0 < n_O$,
  $\mathcal{T}_d(0) = \emptyset$ additionally makes $\mathcal{H}_1 = \mathcal{H}_2$, giving
  $|\tilde{\mathcal{Z}}_d| = 2 n_O$).
- **Lean verification and counterexample**:
  - `Papers.arxiv_2506_20216.heuristicH1_inter_heuristicH3` proves that for $\kappa < n_O$,
    $\mathcal{H}_1 \cap \mathcal{H}_3 = \{\mathbf{1}_{\mathcal{T}_d(\kappa + 1)}\}$.
  - `Papers.arxiv_2506_20216.card_approxVertexSet_eq_sub_one` proves
    $|\tilde{\mathcal{Z}}_d| = 2^\kappa + 3(n_O - \kappa) - 1$ for all $1 \le \kappa < n_O$.
  - `Papers.arxiv_2506_20216.algo1_illustrative_example_fin5_kappa2` instantiates the paper's
    five-origin, $\kappa = 2$ example (`Fin 5`) and verifies both
    $|\mathcal{H}_0| + |\mathcal{H}_1| + |\mathcal{H}_2| + |\mathcal{H}_3| = 13$ and
    $|\tilde{\mathcal{Z}}_d| = 12 \neq 2^2 + 3(5 - 2)$.

## Source & Attribution

- **Title**: *Speed-Aware Network Design: A Parametric Optimization Approach*
- **Author(s)**: Ugo Rosolia, Marc Bataillou Almagro, George Iosifidis, Martin Gross, Georgios Paschos
- **Copyright**: Original source copyright notice `Ugo Rosolia, Marc Bataillou Almagro, George Iosifidis, Martin Gross, and Georgios Paschos`, dedicated to the public domain under the CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.20216 (`arXiv:2506.20216v1`, `arXiv:2506.20216v1`); arXiv `math.OC` (2025-06-25)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalized theorem in `Papers.arxiv_2506_20216` (and its reusable concave-closure prerequisite
`PaperLib.Optimization.Combinatorial.ConcaveClosure`) is proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero assumed
conjecture or conditional hypotheses. Empirical solver runtime tables on randomly generated
instances in Section 5 (`Tables 1–3`) are numerical experiments rather than mathematical theorems;
all theoretical properties cited in Section 5 (the baseline $\gamma = 0$ equivalence with
$\mathbb{P}_1$, parametric monotonicity of total Next-Day Delivery coverage and truck cost with
respect to $\gamma$, exactness of the approximate parametric coverage on all combinations of the
top $\kappa$ origins, lower-bound domination of the approximate concave closure, primal upper
bounds and monotonic improvement of the approximate MILP under subset enlargement, and exact
recovery when $\kappa \ge n_O$) are proved formally.

## Module Structure

All paper declarations reside inside `namespace Papers.arxiv_2506_20216` and are exported via
`Papers/arxiv_2506_20216.lean`:

- `Papers/arxiv_2506_20216/Defs.lean`: directed middle-mile graph `TransportNetwork`
  ($\mathcal{V} = \mathcal{O} \cup \mathcal{D} \cup \mathcal{H}$), walk transit times and short-path
  indicators (`walkTransitTime`, `IsShortWalk`, `shortWalkWeight`), multicommodity demand and
  active simple paths `CommodityDemand`, and origin item sets `OriginInventory`.
- `Papers/arxiv_2506_20216/Model.lean`: unsplittable binary path selection (`IsBinaryPathSel`,
  `existsUnique_activePath`), multicommodity link flow `arcFlow` and vertex excess conservation
  (`excessAt_arcFlow`, `excessAt_arcFlow_hub`), minimum-cost MCND-U $\mathbb{P}_1$
  (`\eqref{eq:prob_formulation_cost}`, `IsFeasibleP1`, `optCostP1`, `IsOptimalP1`,
  `exists_isOptimalP1`), and dependent speed variables `speedVarOfPathSel`
  (`\eqref{eq:speed_variable}`).
- `Papers/arxiv_2506_20216/Coverage.lean`: subset unique-item union counts (`subsetUniqueItems`,
  `uniqueItemCount`), submodularity (`isSubmodular_uniqueItemCount`) and diminishing returns
  (`uniqueItemCount_diminishing_returns`), and the multilinear coverage function `coverageFun`
  (`\eqref{eq:Id_function}`), including exact binary evaluation, singleton coverage, binary
  diminishing returns, and the two-origin Venn formula `coverageFun_twoOrigins`
  (`\eqref{eq:example-Ud}`).
- `Papers/arxiv_2506_20216/ParametricMILP.lean`: hypercube vertex set `hypercubeVertexSet`
  (`\eqref{eq:set_CPT}`, cardinality $2^{n_O}$), parametric LP concave closure `paramCoverage`
  (`\eqref{eq:interpGV}`), Proposition 1 (`prop1_unique_simplex_witness`,
  `prop1_paramCoverage_exact`), speed-aware MCND-U $\mathbb{P}_2$ (`\eqref{eq:prob_formulation}`),
  exact MILP equivalence (`\eqref{eq:prob_formulation_joint_optimization}`,
  `optValMILP_eq_optValP2`, `isOptimalMILP_iff`), continuous-relaxation inner-$\alpha$ LP
  minimization (`exists_min_objMILP_simplex_eq`), baseline $\gamma = 0$ equivalence with
  $\mathbb{P}_1$ (`optValP2_zero_eq_optCostP1`), and parametric $\gamma$-tradeoff monotonicity
  (`p2_gamma_tradeoff_monotone`).
- `Papers/arxiv_2506_20216/Approximation.lean`: individual-coverage origin ranking
  (`originRanking`, `topOrigins`), Algorithm 1 (`\label{algo:unique_item_app}`,
  `heuristicH0`–`heuristicH3`, `approxVertexSet`), family-sum identity $2^\kappa + 3(n_O - \kappa)$
  (`sum_card_heuristics`), upper bound `card_approxVertexSet_le`, exact $\mathcal{H}_1 \cap \mathcal{H}_3$
  overlap (`heuristicH1_inter_heuristicH3`) and exact union cardinality
  $2^\kappa + 3(n_O - \kappa) - 1$ for $1 \le \kappa < n_O$ (`card_approxVertexSet_eq_sub_one`),
  approximate parametric coverage `approxParamCoverage` (`\eqref{eq:interpGV_app}`), approximate
  MILP bounds and exact recovery at $\kappa \ge n_O$, and concrete Section 4.3 witnesses.
- `Papers/arxiv_2506_20216/Examples.lean`: concrete network benchmarks formalizing the two-origin
  Venn coverage (`60, 50, 90`) and midpoint concave-closure separation (`55 > 50`), and the
  7-vertex, 9-commodity hub-consolidation vs speed-path network (`6` and `7` vs `9` trucks)
  demonstrating global optimality and strict cost/coverage tradeoff shifts between $\gamma = 0$ and
  $\gamma = 1$.

Companion reusable theory on finite-point parametric LP concave closures and Boolean hypercube
interpolation is formalized in `PaperLib/Optimization/Combinatorial/ConcaveClosure.lean`.
Statement discrepancies and formalization notes are documented in `## Formalization Notes`.
