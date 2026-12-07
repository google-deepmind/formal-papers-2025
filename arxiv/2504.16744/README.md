# Traffic-Oblivious Multi-Commodity Flow Network Design

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Markus Chimani and Max Ilsen,
*"Traffic-Oblivious Multi-Commodity Flow Network Design"* (`arXiv:2504.16744`,
DOI `10.4230/LIPIcs.ISAAC.2025.32`), verified with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) plus `PaperLib`'s published Dinur–Steurer (2014)
Set Cover gap reduction `megatheorem` (`dinurSteurer_threeSAT_to_setCover`, used solely for
Observation 4's `o(log |E|)` hardness in `ComplexityLogHardness.lean`).

All 18 compiled numbered statements of `main.tex` (Theorems 1–4,
Observations 1–4, Corollaries 1–5, Lemmas 1–3, and Remarks 1–2) as well as the Figure 2
counterexample and parallel-bundle tightness example are formalized inside
`namespace Papers.arxiv_2504_16744`. For Section 5 (`Lemma 1`, `Corollary 4`, `Theorem 4`),
we formalize both sharp repairs alongside compiled counterexamples showing why literal
`(x, f)`-space basic optimality alone is insufficient without projection to edge weights or
positive direct flow on low edges; for `Observation 4`, we prove both the exact polynomial-time
Set Cover reduction and the full unconditional `c₀ · log |E|` / `o(log |E|)` hardness on 3-layer
DAGs (`gapExcessMMCFS_log_npHard`, `P_eq_NP_of_excessMMCFS_c_log`,
`P_eq_NP_of_excessMMCFS_o_log`; see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Traffic-Oblivious Multi-Commodity Flow Network Design*
- **Author(s)**: Markus Chimani, Max Ilsen
- **Copyright**: © 2025 Markus Chimani and Max Ilsen
- **Source**: https://arxiv.org/abs/2504.16744 (`arXiv:2504.16744v2`); DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2504_16744.Defs` | `CapacitatedDigraph`, flows, traffic matrices, MMCFS, MCPS, MED, and LP relaxation (1) |
| `Papers.arxiv_2504_16744.Structural` | Theorem 1 (`th:super_t`), Observation 3 (`th:direct_flow`), Theorem 2, Corollaries 1–2 |
| `Papers.arxiv_2504_16744.RelatedWork` | Observation 1 (`th:mcf_cps_relationship`), Observation 2 (`th:med_in_mcfs`), Figure 2 |
| `Papers.arxiv_2504_16744.LPApproxTools` | Remark 1, LP duality, single-path extreme-point characterization, perturbation helpers |
| `Papers.arxiv_2504_16744.LPApprox` | Sharp repairs of Lemma 1 (`th:lp_relaxation_bound`), Corollary 4 (`th:saturated_edges`), Theorem 4 (`th:mcfs_approx`) |
| `Papers.arxiv_2504_16744.LPApproxCounterexamples` | Counterexample to literal `(x, f)`-space Lemma 1 and Corollary 4 |
| `Papers.arxiv_2504_16744.LPApproxApproxCex` | Counterexample family to literal `(x, f)`-space Theorem 4 for every `α ∈ (0, 1)` |
| `Papers.arxiv_2504_16744.ComplexityReduction` | Corollary 3 and polynomial-time Set Cover → 3-layer DAG MMCFS reduction |
| `Papers.arxiv_2504_16744.Complexity` | Theorem 3 (3-layer DAG MMCFS NP-hardness) and Observation 4 (constant-factor and `o(log |U|)`-transfer excess inapproximability) |
| `Papers.arxiv_2504_16744.ComplexityLogHardness` | Observation 4 unconditional `c₀ · log |E|` gap NP-hardness and `o(log |E|)` inapproximability via `PaperLib`'s Dinur–Steurer `megatheorem` |
| `Papers.arxiv_2504_16744.TightnessLow` | Potential LP duality, Lemma 2 (`th:mcfs_approx_tightness_low`), Remark 2 (integrality gap) |
| `Papers.arxiv_2504_16744.TightnessHighDefs` | Lemma 3 graph family `tightHighGraph`, integral upper bound, primal-dual optimality |
| `Papers.arxiv_2504_16744.Tightness` | Lemma 3 (`th:mcfs_approx_tightness_high`) and Corollary 5 (`th:mcfs_approx_tightness`) |

## Main Results Mapping

| Source item (`main.tex` line) | Lean declaration(s) in `Papers.arxiv_2504_16744` | Module |
| :--- | :--- | :--- |
| Observation 1 (`th:mcf_cps_relationship`, L445–494) | `exists_mcps_not_routable` | `RelatedWork` |
| Observation 2 (`th:med_in_mcfs`, L504–515) | `med_subset_of_isMMCFSFeasible` | `RelatedWork` |
| Figure 2 (`fig:mcfs_may_not_contain_med`, L524–553) | `exists_cyclic_mmcfs_not_containing_med` | `RelatedWork` |
| Theorem 1 (`th:super_t`, L580–626) | `CapacitatedDigraph.isMMCFSFeasible_iff_fullTrafficMatrix`, `CapacitatedDigraph.isMMCFSFeasible_iff_isEdgeRoutableIn` | `Structural` |
| Observation 3 (`th:direct_flow`, L640–670) | `CapacitatedDigraph.exists_direct_edgeMCF`, `CapacitatedDigraph.exists_direct_mcf_of_isSimple` | `Structural` |
| Theorem 2 (L681–726) | `CapacitatedDigraph.card_div_opt_le_min_meanCap` | `Structural` |
| Corollary 1 (`th:mcfs_trivial_approx`, L728–737) | `CapacitatedDigraph.trivial_approx_ratio`, `CapacitatedDigraph.exists_parallel_bundle_tight_ratio` | `Structural` |
| Corollary 2 (`th:mcfs_unit_cap_approx`, L739–743) | `CapacitatedDigraph.unit_cap_approx_ratio` | `Structural` |
| Corollary 3 (L755–769) | `CapacitatedDigraph.isMMCFSOptimal_iff_isMED_of_unit_cap`, `CapacitatedDigraph.med_iff_mmcfs_unit_cap_small_alpha` | `ComplexityReduction` |
| Theorem 3 (L785–853) | `mmcfs_dag3_npHard` | `Complexity` |
| Observation 4 (L941–946) | `approxPreservingReducible_setCover_excessMMCFS`, `polyTimeReducible_gapSetCoverFn_gapExcessMMCFSFn`, `gapExcessMMCFS_npHard`, `P_eq_NP_of_excessMMCFS_approx_const`, `exists_setCover_approx_of_excessMMCFS_o_log`, `gapExcessMMCFS_log_npHard`, `P_eq_NP_of_excessMMCFS_c_log`, `P_eq_NP_of_excessMMCFS_o_log` | `Complexity`, `ComplexityLogHardness` |
| Remark 1 (L1007–1022) | `CapacitatedDigraph.uniform_lp_feasible`, `CapacitatedDigraph.uniform_lp_optimal` | `LPApproxTools` |
| Lemma 1 (`th:lp_relaxation_bound`, L1042–1133) | `CapacitatedDigraph.card_low_le_card_saturated_of_projected_basic`, `CapacitatedDigraph.card_low_le_card_saturated_of_direct_basic` (counterexample: `counterexample_lp_relaxation_bound_and_saturated_edges`) | `LPApprox`, `LPApproxCounterexamples` |
| Corollary 4 (`th:saturated_edges`, L1138–1155) | `CapacitatedDigraph.exists_saturated_on_alt_path_of_projected_basic`, `CapacitatedDigraph.exists_saturated_on_alt_path_of_direct_basic` (counterexample: `counterexample_lp_relaxation_bound_and_saturated_edges`) | `LPApprox`, `LPApproxCounterexamples` |
| Theorem 4 (`th:mcfs_approx`, L1172–1218) | `CapacitatedDigraph.lp_rounding_approx_of_projected_basic`, `CapacitatedDigraph.lp_rounding_approx_of_direct_basic` (counterexample: `counterexample_lp_rounding_approx`) | `LPApprox`, `LPApproxApproxCex` |
| Lemma 2 (`th:mcfs_approx_tightness_low`, L1233–1282) | `approx_ratio_tight_inv_alpha` | `TightnessLow` |
| Lemma 3 (`th:mcfs_approx_tightness_high`, L1418–1490) | `approx_ratio_tight_two_family`, `tendsto_tight_two_ratio`, `approx_ratio_tight_two` | `Tightness` |
| Corollary 5 (`th:mcfs_approx_tightness`, L1494–1498) | `approx_ratio_tight` | `Tightness` |
| Remark 2 (L1500–1510) | `integrality_gap_med_eq_univ`, `integrality_gap_tree_example` | `TightnessLow` |

## Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than re-proving background
theory:

- `TauCeti.Combinatorics.Network.Excess` / `TauCeti.Combinatorics.Network.WalkFlow`: flow
  conservation, `excessAt`, `ArrowWalk`, and `walkAssignment` for multi-commodity network flows.
- `Cslib.Complexity.NP`, `Cslib.Complexity.PolyTime`, `Cslib.Complexity.NPCompleteness`,
  `Cslib.Complexity.Inapproximability`: `PolyTime`, `ComputableInPolyTime`, `NPHard`,
  `ApproxPreservingReducible`, `SetCover`, `GapSetCover`, and `GapSetCover_npHard`.
- `PaperLib.Computability.Complexity.RazSafra`, `CookLevin.Reduction`, and
  `PolynomialTime.CslibBridge`: Cook–Levin 3-SAT completeness, multi-stack to multi-tape
  polynomial-time bridges, and `PaperLib`'s published Dinur–Steurer (2014) Set Cover gap reduction
  `megatheorem` (`dinurSteurer_threeSAT_to_setCover`).
- `Mathlib.Analysis.Convex.Extreme`: `Set.extremePoints` for basic optimal solutions of LP (1).

## Formalization Notes

1. **Basic optimal solutions in Section 5 (`Lemma 1` / `th:lp_relaxation_bound`, `main.tex:1042-1133`; `Corollary 4` / `th:saturated_edges`, `main.tex:1138-1155`; `Theorem 4` / `th:mcfs_approx`, `main.tex:1172-1218`; `arXiv:2504.16744`)**:
   In Section 5, the proof of `Lemma 1` characterizes a basic optimal solution `x*` of the LP
   relaxation of ILP (1) by the absence of nonzero perturbations `p` of the edge-weight vector `x`
   such that `x* ± p` remain feasible—that is, extreme points of the projected edge-weight
   polytope `P_x = {x | ∃ f, LPFeasible α (x, f)}` (`IsProjectedBasicLPOptimal`). In the full
   `(x, f)`-space of ILP (1) (`IsBasicLPOptimal`), however, an extreme point `(x*, f*)` can have a
   low-weight edge `e` (`0 < x*_e < α`) carrying zero direct flow (`f*_e(e) = 0`) while carrying
   transit flow for a distinct commodity `c ≠ e`, in which case decreasing `f*_e(e)` is blocked by
   the nonnegativity constraint `f*_e(e) ≥ 0`.
   - **Compiled counterexamples (standard Lean axioms)**:
     - `Papers.arxiv_2504_16744.counterexample_lp_relaxation_bound_and_saturated_edges`
       (`LPApproxCounterexamples.lean`) exhibits, for every `α ∈ (0, 1)`, a finite simple
       capacitated DAG and a basic optimal solution `(x*, f*)` of LP (1) in `(x, f)`-space that
       has zero saturated edges (`|H| = 0`) yet a strictly positive low-weight edge (`|L| = 1`)
       whose alternative path contains no saturated edge—refuting literal `(x, f)`-space versions
       of both `Lemma 1` and `Corollary 4`.
     - `Papers.arxiv_2504_16744.counterexample_lp_rounding_approx` (`LPApproxApproxCex.lean`)
       exhibits, for every `α ∈ (0, 1)`, a finite simple capacitated DAG, an `(x, f)`-space basic
       optimal solution `(x*, f*)`, and a feasible integral solution `O` with
       `max(1 / α, 2) * |O| < |roundedEdges x*|`, refuting literal `(x, f)`-space `Theorem 4`.
   - **Sharp repairs (`LPApprox.lean`)**: We prove two clean, tight repairs for all three results:
     - *Repair 1 (projected extreme point `IsProjectedBasicLPOptimal α x`)*:
       `card_low_le_card_saturated_of_projected_basic`,
       `exists_saturated_on_alt_path_of_projected_basic`, and
       `lp_rounding_approx_of_projected_basic`.
     - *Repair 2 (full `(x, f)`-space extreme point `IsBasicLPOptimal α (x, f)` with positive
       direct flow on low edges `∀ e ∈ G.lowEdges α x, 0 < f e e`)*:
       `card_low_le_card_saturated_of_direct_basic`,
       `exists_saturated_on_alt_path_of_direct_basic`, and
       `lp_rounding_approx_of_direct_basic`.
     Moreover, all Section 6 tightness constructions (`approx_ratio_tight_inv_alpha`,
     `approx_ratio_tight_two_family`, `approx_ratio_tight`) satisfy both repaired hypotheses
     simultaneously.

2. **Parameter bounds in the Theorem 3 and Lemma 3 constructions (`main.tex:807-812`, `main.tex:1437-1439`; `arXiv:2504.16744`)**:
   - In the Theorem 3 Set Cover reduction (`main.tex:807-812`), each element `u ∈ U` creates two
     item commodities `v_u t` and `v'_u t` of demand `α * ε`, so routing all `2 * |U|` item
     commodities through the residual capacity `1 - α` of a set's two-path `{v_S z_S, z_S t}`
     requires `2 * |U| * α * ε ≤ 1 - α` (stronger than the displayed factor `1 / α²` for all
     `α ∈ (0, 1)`, since `1 / (2 * α) < 1 / α²` whenever `0 < α < 2`). Our formalization sets
     `scCapItem α n = (1 - α) / (2 * ((n : ℚ) + 1))`
     (in `ComplexityReduction.lean`, where `n = |U|`), which satisfies the required bound for
     all `α ∈ (0, 1)`.
   - In the Lemma 3 tightness family (`main.tex:1437-1439`), each edge `y_j z_j ∈ E_B` carries
     `k` residual commodities `(x_i, z_j)` of demand `1 - α` each, so the integral solution
     `E_1 ∪ E_B ∪ E_v` requires `(1 - α) * B ≥ k * (1 - α)`, i.e., `B ≥ k`, in addition to
     `B > k * ε / (1 - α)`. Our formalization sets `tightHighB α k = (k : K) + 2 / (2 * α - 1)`
     (in `TightnessHighDefs.lean`), which satisfies both required bounds for `α ∈ (1/2, 1)`.

3. **Observation 4 inapproximability (`main.tex:941-946`; `arXiv:2504.16744`)**:
   The Set Cover reduction in `ComplexityReduction.lean` and `Complexity.lean` preserves excess
   objective value exactly (`scToMMCFSInstance_optExcess_eq`: `optExcess = minSetCover`) on
   3-layer DAGs in polynomial time (`approxPreservingReducible_setCover_excessMMCFS`). From this
   we prove:
   - Unconditional NP-hardness of constant-factor excess approximation on 3-layer DAGs
     (`gapExcessMMCFS_npHard`, `P_eq_NP_of_excessMMCFS_approx_const`) via
     `Cslib.Complexity.GapSetCover_npHard` under standard Lean axioms.
   - Exact polynomial-time transfer of any `o(log |E|)`-approximation algorithm for excess MMCFS
     on 3-layer DAGs into an `o(log |U|)`-approximation algorithm for Set Cover
     (`exists_setCover_approx_of_excessMMCFS_o_log`) under standard Lean axioms.
   - Full unconditional logarithmic gap NP-hardness (`gapExcessMMCFS_log_npHard`) and
     `c₀ · log |E|` / `o(log |E|)` → `P = NP` inapproximability (`P_eq_NP_of_excessMMCFS_c_log`,
     `P_eq_NP_of_excessMMCFS_o_log`) in `ComplexityLogHardness.lean`, by bridging
     `PaperLib.Computability` (`CookLevin.Reduction` and `PaperLib`'s published Dinur–Steurer 2014
     `megatheorem` `dinurSteurer_threeSAT_to_setCover`) to `Cslib.Complexity` (`Turing.MultiTapeTM`).
