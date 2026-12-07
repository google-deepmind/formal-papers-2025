# Lean 4 Formalization of `arXiv:2508.12164v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Matteo Bergamaschi, Sara Venturini,
Francesco Tudisco, and Francesco Rinaldi, *An Efficient Network-aware Direct Search Method for
Influence Maximization* (`arXiv:2508.12164v2`).

All declarations live in `namespace Papers.arxiv_2508_12164` and are proved under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external
axioms.

## Formalization Notes

The following minor typographical and pseudocode discrepancies were identified in the compiled LaTeX source (`main_arxiv.tex`, `arXiv:2508.12164v2`) during formalization. Each item is accompanied by a machine-checked counterexample and a repaired formalization in `Papers/arxiv_2508_12164/` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Algorithm 1 (Section 3.2, `main_arxiv.tex:238,244`) — initial seed sum and threshold time index**:
   - *Discrepancy (line 238, line 248)*: Algorithm 1 initializes `s ← 0` and updates `s ← s + (1 - \gamma)^{t+1} x(t+1)_j`, omitting the `t = 0` term `\sum_j x_j(0)` present in eq. (1) (`s_j = \sum_{t=0}^\infty (1 - \gamma)^t x_j(t)`, `main_arxiv.tex:129–132`).
   - *Discrepancy (line 244)*: Inside the propagation loop, Algorithm 1 applies `f_{j,t}` rather than `f_{j,t+1}` when computing `x(t+1)_j`, shifting the threshold bounds by one time step relative to eq. (9) (`main_arxiv.tex:201`) and eq. (11) (`main_arxiv.tex:221–222`, defined for `t > 0`).
   - *Witnesses & repair*: On the connected 3-node path `path3Graph`, `Papers.arxiv_2508_12164.literalAlg1_omits_initial_seed` shows literal `gipPropIterateLiteral` produces `s = 0` at every iteration while `gipTotalInfluence = 1`, and `Papers.arxiv_2508_12164.literalAlg1_shifted_threshold` shows `x(1)_1` differs (`0` vs. `1/2`). Initializing `s₀ = ∑ j, x₀ j` and evaluating `f_{j,t+1}` (`gipPropStep`, `gipPropIterate`) matches the partial sums of eq. (1) (`gipPropIterate_invariant`) and converges in finite steps (`gipPropIterate_terminates`).

2. **Algorithm 2 Step 1 (Section 3.3, `main_arxiv.tex:276`) — Katz centrality top-`B` initialization**:
   - *Discrepancy*: Line 276 selects the initial seed set `A` of cardinality `B` via the equality `h_{i,0} c_i = h_{j,0} c_j` for all `i ∉ A`, `j ∈ A`, rather than the top-`B` ordering condition `h_{i,0} c_i ≤ h_{j,0} c_j`.
   - *Witness & repair*: On `path3Graph` with uniform edge weight `1/4`, `\gamma = 1/2`, `h₀ = 1`, and `B = 1`, the exact Katz centrality is `c = (5/31, 9/31, 5/31)` and no `A ∈ \Omega^1` satisfies the literal equality (`Papers.arxiv_2508_12164.literalAlg2_katzEquality_unsatisfiable`). Replacing `=` with `≤` (`IsKatzTopB`) admits a valid initial seed set `{1}` (and `exists_isKatzTopB` establishes existence for all `B ≤ |V|`).

3. **Equation (12) (Section 4, `main_arxiv.tex:295`) — missing `z_j = 1` quantifier on `C(z)`**:
   - *Discrepancy*: The displayed definition of `C(z)` writes `y_i = 1 ⇒ ∃ j s.t. (i,j) ∈ E ∨ z_i = 1`, omitting the condition `z_j = 1` on the neighbor `j`. Lines 297–301 (`(ii) connected to an active node in z`), line 343 (`connected by an arc with z^{(r)}`), and Figure 1 clarify that `j` must be active in `z`.
   - *Witness & repair*: On every connected graph with `|V| ≥ 2`, every vertex has at least one neighbor `j`, so literal eq. (12) (`literalCandidateSet`) equals all of `\Omega^B` (`Papers.arxiv_2508_12164.literalCandidateSet_eq_omegaB_of_connected`; on the 15-vertex Figure 1 graph, `literalCandidateSet` has cardinality `105 = |\Omega^2|` whereas `l1Neighborhood ∩ nadsCandidateSet` has cardinality `9` vs. `27` for `l1Neighborhood`, proved in `fig1_neighborhood_counts`). Enforcing `j ∈ z` in `nadsCandidateSet` recovers the intended neighborhood reduction.

4. **Algorithm 3 Phase 3 (Section 4, `main_arxiv.tex:347–348`) — missing re-poll after incrementing `d`**:
   - *Discrepancy*: Optional Step 5 (`POLL step (Phase 3 - Optional)`) increments `d` when `d < d_{max}` and proceeds directly to Step 6 (`Termination check`) without evaluating the enlarged neighborhood `N(z^{(r)}, d)` before termination. When Phase 1 and Phase 2 find no improvement at the current radius `d`, Step 6 immediately outputs `z^{(r)}`, which need not be locally optimal at the incremented radius.
   - *Witness & repair*: On the connected 4-node path `path4Graph` with `B = 2`, initial `d = 2`, and `d_{max} = 4`, `Papers.arxiv_2508_12164.literalAlg3_phase3_fails_dLocalMax` shows literal Phase 3 terminates at `({0, 1}, 4)` with `¬ IsDLocalMax s 2 4 {0, 1}`. Theorem 1 (`nads_converges_dLocalMax`) holds faithfully for any fixed `d` (optional Phase 3 inactive), and re-polling `N(z^{(r)}, d)` whenever `d` increases (`nadsExpandedTrace` / `nadsExpandedOutput`) guarantees finite-time convergence to a `d_{max}`-local maximum (`nads_phase3_converges_dMaxLocalMax`).

## Source & Attribution

- **Title**: *An Efficient Network-aware Direct Search Method for Influence Maximization*
- **Author(s)**: Matteo Bergamaschi, Sara Venturini, Francesco Tudisco, Francesco Rinaldi
- **Copyright**: Copyright © 2025 Matteo Bergamaschi, Sara Venturini, Francesco Tudisco, Francesco Rinaldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12164 (`arXiv:2508.12164v2`); arXiv cs.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

- [`Papers/arxiv_2508_12164.lean`](Papers/arxiv_2508_12164/): root export module importing all four submodules.
- [`Papers/arxiv_2508_12164/Formulation.lean`](Papers/arxiv_2508_12164/Formulation.lean): Section 3.1 ("Problem Formulation", lines 125–176) — feasible domain `omegaB` (`\Omega^B`, with bijection `omegaBEquiv` to `{0, 1}^V` vectors summing to `B`), binary indicator vectors `binaryVec`, Hamming/`L^1` metric `l1Dist` (with `2 ≤ l1Dist` for distinct points in `\Omega^B` and single-swap characterization), `l1Neighborhood` (`N(z, d)` and exact `2`-neighborhood size `1 + B(|V| - B)`), extreme barrier `extremeBarrier` into `WithBot ℝ`, `d`-local optimality `IsDLocalMax`, the MINLP formulation `IsMINLPFeasible`, its reduction `minlp_binary_reduction` / `minlp_max_eq_binary_max` / `minlp_max_eq_binaryVec_max` to binary optimization over `\Omega^B`, and the non-vacuity witness `formulation_fin4_witness`.
- [`Papers/arxiv_2508_12164/GIPModel.lean`](Papers/arxiv_2508_12164/GIPModel.lean): Section 3.2 ("The GIP Model", lines 179–255) & Sections 5–6 non-submodularity claim — weighted undirected graph admissibility `IsGraphWeight`, average edge weight `avgEdgeWeight`, clipping map `gipClip`, geometric threshold bounds `gipLowerBound` / `gipUpperBound`, GIP state trajectory `gipState`, discounted cumulative influence `gipTotalInfluence` / `gipSetInfluence`, summability (`summable_gipState_geom`), nonnegativity, monotonicity, repaired Algorithm 1 (`gipPropStep`, `gipPropIterate`, `gipPropIterate_invariant`, `gipPropIterate_terminates`), literal Algorithm 1 formalization notes witnesses (`literalAlg1_omits_initial_seed`, `literalAlg1_shifted_threshold`), and a proof that GIP influence is non-submodular (`exists_gipSetInfluence_not_isSubmodular` via `TauCeti.IsSubmodular` on `path3Graph`).
- [`Papers/arxiv_2508_12164/CDS.lean`](Papers/arxiv_2508_12164/CDS.lean): Section 3.3 ("CDS Method", lines 257–282) — Katz centrality `katzCentrality`, row-sum Schur stability criterion `isSchurStable_smul_of_rowSum_lt_one`, fixed-point equation, Neumann series (`katzCentrality_hasSum`), nonnegativity, top-`B` initialization `IsKatzTopB` (`exists_isKatzTopB`), literal Algorithm 2 equality formalization note witness (`literalAlg2_katzEquality_unsatisfiable`), and finite-time convergence of Algorithm 2 (`cds_converges_dLocalMax`, `cds_gip_converges_dLocalMax`).
- [`Papers/arxiv_2508_12164/NaDS.lean`](Papers/arxiv_2508_12164/NaDS.lean): Section 4 ("NaDS Method", lines 284–351) — network-aware candidate set `nadsCandidateSet` (`C(z)`), Phase 1 / Phase 2 disjoint partition of `N(z, d)`, literal eq. (12) formalization note (`literalCandidateSet_eq_omegaB_of_connected`), exact 15-vertex Figure 1 (`Images/NaDS_example_new.png`) neighborhood comparison (`27` CDS vs. `9` NaDS vs. `105` literal eq. (12)), Algorithm 3 (`nadsStep`, `nadsTrace`, `nadsOutput`), **Theorem 1** (`nads_converges_dLocalMax`, `nads_gip_converges_dLocalMax`), Phase 3 analysis (`literalAlg3_phase3_fails_dLocalMax` and repaired re-polling `nads_phase3_converges_dMaxLocalMax`), and the joint GIP + NaDS benchmark witness `nads_path3_gip_witness`.

### Experimental Sections & Discrepancies

- **Empirical sections**: Section 5 (`Numerical Experiments`), Section 6 (`Conclusions`), Appendix A (`Tests on artificial graphs`), and Appendix B (`Additional Results`) report empirical experiments on real-world SNAP networks and synthetic LFR benchmarks, plots, and future-work discussion. Their mathematical observation that GIP influence need not be submodular (lines 639 and 679) is formally proved in `GIPModel.lean` (`exists_gipSetInfluence_not_isSubmodular`); empirical benchmark figures and tables carry no additional mathematical theorems.
- **Formalized repairs and formalization notes**: Four minor formula/pseudocode discrepancies in the compiled preprint (`arXiv:2508.12164v2`) are documented in `## Formalization Notes` alongside machine-checked counterexamples and verified repairs under standard Lean axioms.
