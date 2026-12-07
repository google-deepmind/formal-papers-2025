# Production Planning Under Demand and Endogenous Supply Uncertainty

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mike Hewitt and Giovanni Pantuso, *Production Planning Under Demand and
Endogenous Supply Uncertainty*, `arXiv:2506.23780v1`, under standard Lean axioms.

## Source & Attribution

- **Title**: *Production Planning Under Demand and Endogenous Supply Uncertainty*
- **Author(s)**: Mike Hewitt, Giovanni Pantuso
- **Copyright**: Copyright © 2025 Mike Hewitt, Giovanni Pantuso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23780 (`arXiv:2506.23780v1`); DOI: https://doi.org/10.1287/ijoc.2023.0067; INFORMS Journal on Computing 0(0). 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical formulations, propositions, lemmas, corollaries, algorithmic termination and
optimality guarantees, valid inequalities, expected-value benchmark definitions, and McCormick
linearizations of `arXiv:2506.23780v1` are formalized in `namespace Papers.arxiv_2506_23780`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems or conditional conjecture hypotheses. Empirical solver runtime tables and randomly
sampled numerical benchmark statistics in Section 5 (`CPLEX 20.1` solve percentages and timing
averages across 1,200 generated instances) are computational experiments outside theorem scope;
the mathematical Value of Stochastic Solution (`VSS`) definitions and bounds from Section 5.3 are
formalized in `ValidIneqAndVSS.lean`.

## Module Map

- `Papers/arxiv_2506_23780/Defs.lean`: Core `PPDesup` instance carrier, standing economic and
  structural hypotheses (`PPDesup.Regular`, `PPDesup.DisjointLevelIntervals`), first-stage and
  two-stage feasibility predicates (`PPDesup.IsFirstStageFeasible`, `PPDesup.IsFeasible`,
  `PPDesup.IsTightenedFeasible`), tightened upper-bound equivalence, and bounded optimal objective
  value `PPDesup.optVal` (Section 3.2).
- `Papers/arxiv_2506_23780/Model.lean`: Endogenous production-level-to-distribution mapping
  (`PPDesup.activeLevel`, `PPDesup.activeDist`, `PPDesup.deltaOfY`), uniqueness of binary
  distribution indicators (`PPDesup.delta_eq_deltaOfY`), product cardinality formula
  `|D_p| = ∏_{f ∈ F} |L_{pf}|`, baseline nonnegativity `0 ≤ v^*_{PP-DESUP}`, and the concrete
  two-facility, two-level, four-distribution tree instance (`fig1Example`) from Figure 1 and
  Table 1 (Section 3.2).
- `Papers/arxiv_2506_23780/MasterAndRMP.lean`: Second-stage scenario recourse LP and closed-form
  inspection solution (`PPDesup.scenarioRev`), separable master problem `MP` and exact
  reformulation identity `v^*_{MP} = v^*_{PP-DESUP}`, relaxed master problem `RMP`, unboundedness
  without upper bounds, scenario inventory bound `\bar{Z}_{pds}`, and revenue upper bound `M_p`
  (Sections 4.1–4.2).
- `Papers/arxiv_2506_23780/OptimalityCuts.lean`: Excess/shortage scenario partition
  (`\mathcal{S}^\uparrow`, `\mathcal{S}^\downarrow`), partitioned revenue formula, Benders-based
  optimality cut separation (Proposition 1), neighborhood cut-off under invariant scenario
  partitions (Corollary 2), finite cut-family cardinality `∑_{p ∈ P} ∑_{d ∈ D_p} 2^{|S_{pd}|}`,
  four-way scenario partition validity proof (`\mathcal{S}^A, \mathcal{S}^B, \mathcal{S}^C,
  \mathcal{S}^D` of Figure 2; Lemmas 3–5), and global cut validity (Proposition 6) (Section 4.3).
- `Papers/arxiv_2506_23780/Convergence.lean`: Full-cut exactness (Proposition 7), Algorithm 1
  (`BBM`) execution trace, strict cut-set growth, unconditional finite-iteration termination bound
  (`≤ ∑_{p ∈ P} ∑_{d ∈ D_p} 2^{|S_{pd}|}`), and exact / `ε`-gap optimality guarantees
  (Section 4.4).
- `Papers/arxiv_2506_23780/ValidIneqAndVSS.lean`: A priori valid inequalities `VI1` and `VI2`
  (Proposition 8), dominance `VI2 ≤ VI1`, tightened RMP bounds, and endogenous Value of Stochastic
  Solution (`VSS_supply`, `VSS_demand`, `VSS_full`) bounds (Sections 4.5 and 5.3).
- `Papers/arxiv_2506_23780/Linearization.lean`: Exact binary-continuous McCormick linearization of
  PP-DESUP and optimal-value equivalence `v^*_{Lin} = v^*_{PP-DESUP}` (Appendix A).
- `Papers/arxiv_2506_23780.lean`: Top-level umbrella module re-exporting all seven paper modules.
