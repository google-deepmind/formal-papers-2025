# Observable sets for Schrödinger equations on combinatorial graphs (`arXiv:2511.10358`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Zhiqiang Wan and Heng Zhang, *Observable sets for Schrödinger equations on combinatorial graphs* (`arXiv:2511.10358`), proved without `sorry` and strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Observable sets for Schrödinger equations on combinatorial graphs*
- **Author(s)**: Zhiqiang Wan, Heng Zhang
- **Copyright**: Copyright © 2026 Zhiqiang Wan, Heng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10358 (`arXiv:2511.10358v3`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, remark, and appendix result in Wan and Zhang (`arXiv:2511.10358`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero custom axioms and zero external conditional hypotheses:

- **Section 1 (Setup & Main Results)**: Discrete Schrödinger Hamiltonians $H = -\Delta_{\mathrm{disc}} + V$ on $\ell^2(\mathcal{V})$, unitary Schrödinger and heat observability predicates, local arithmetic condition (LAC), $\gamma$-thickness, and lower Beurling density.
- **Section 2 (Observable Sets on Lattices $\mathbb{Z}$ and $\mathbb{Z}^d$)**:
  - Equivalence of Schrödinger observability at some time, observability at any time, and LAC for asymptotically constant potentials $V(n) \to c$ on $\mathbb{Z}$ (`thm:1dZ`, `prop:some-time-LAC-asymptotic-c`, `prop:some-any-asymptotic-c`).
  - Sharpness of the $\gamma = \tfrac{1}{2}$ thickness threshold, the $2\mathbb{Z}$ counterexample, and the $9\mathbb{Z} \cup (9\mathbb{Z} + 3)$ vs. $9\mathbb{Z} \cup (9\mathbb{Z} + 1)$ witnesses.
  - Equivalence of heat observability at some time, heat observability at any time, and LAC on $\mathbb{Z}$ (`thm:heat-local-arithmetic-Z`).
  - Counterexample on $\mathbb{Z}^2$ showing $\gamma$-thickness for every $\gamma < 1$ does not imply observability (`rem:density-one-nonobservable-Z2`, `prop:Z2`), and observability at any time for all cofinite subsets on $\mathbb{Z}^d$ ($d \ge 1$) with bounded potentials (`thm:Z^d`).
- **Section 3 (Finite Graphs and Discrete Tori $T_N^d$)**:
  - Gramian equivalence between some-time observability, any-time observability, and absence of hidden eigenfunctions on finite graphs (`thm:finite`).
  - Zero-set cardinality for $\sin(2\pi \langle k, x\rangle / N)$ (`prop:zero-count`), product eigenfunctions $\Psi_r$ and exact unobservable set sizes (`thm:product-size`), 1D torus arithmetic gcd criterion and high-density unobservable sets on $T_{N_m}^d$ (`thm:tori`), vanishing density $|E_{\mathrm{prod}}| / N^d \to 0$ of the product construction along odd primes, and Donoho–Stark support optimality in $\mathcal{V}_r$ (`prop:Vr-optimal`).
- **Appendix A (Discrete Logvinenko–Sereda Approach)**:
  - Discrete Logvinenko–Sereda inequality proved from uniform-density Duffin–Schaeffer frame bounds (`lem:app-discrete-LS`), multiplier covering (`lem:app-multiplier-cover`), and alternative derivation that $\tfrac{1}{2}$-thickness implies observability on $\mathbb{Z}$ (`prop:app-half-thick-some-time`).

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
| --- | --- | --- |
| §1 (Operators, observability) | [Defs.lean](Papers/arxiv_2511_10358/Defs.lean) | `obsProj`, `graphLaplacianCLM`, `potentialCLM`, `schrodingerOp`, `schrodingerEvo`, `heatEvo`, `ObservableAtTime`, `HeatObservableAtTime` |
| §1, App. A (Graphs, LAC, thickness, density) | [LatticesAndDensity.lean](Papers/arxiv_2511_10358/LatticesAndDensity.lean) | `lattice1Graph`, `latticeGraph`, `torusGraph`, `localWindow`, `localGcd`, `SatisfiesLAC`, `IsThick`, `IsThickZ`, `lowerBeurlingDensity` |
| §2.1 (`lem:local-estimate-H0-c`, `lem:no-hidden-eigenfunctions-asymptotic-c`, `lem:arithmetic-quasimodes-H0`) | [LocalArithmetic.lean](Papers/arxiv_2511_10358/LocalArithmetic.lean) | `localEstimate_H0_c`, `no_hidden_eigenfunctions_asymptotic_c`, `arithmetic_quasimodes_H0` |
| §2.1–2.2 (`thm:1dZ`, `thm:heat-local-arithmetic-Z`, remarks) | [OneDimLattice.lean](Papers/arxiv_2511_10358/OneDimLattice.lean) | `observableAtSomeTime_iff_satisfiesLAC`, `oneDimLattice_observability_tfae`, `satisfiesLAC_of_isThickZ_half`, `mod9_witnesses`, `oneDimLattice_heat_observability_tfae` |
| §2.3 (`rem:density-one-nonobservable-Z2`, `prop:Z2`, `thm:Z^d`) | [HigherDimLattice.lean](Papers/arxiv_2511_10358/HigherDimLattice.lean) | `isThick_offDiag2D`, `not_observableAtAnyTime_offDiag2D`, `observableAtAnyTime_latticeGraph_of_compl_finite` |
| §3.1 (`thm:finite`) | [FiniteGraphs.lean](Papers/arxiv_2511_10358/FiniteGraphs.lean) | `finiteGraph_observability_tfae`, `not_observableAtSomeTime_of_hidden_eigenfunction`, `not_observableAtAnyTime_of_hidden_eigenfunction` |
| §3.2 (`prop:zero-count`, `thm:product-size`) | [DiscreteToriProduct.lean](Papers/arxiv_2511_10358/DiscreteToriProduct.lean) | `torusEigval`, `zeroSet_torusSin`, `productEigenfunc`, `E_prod`, `productConstruct_unobservable_and_card` |
| §3.2 (`thm:tori`, prime remark, `prop:Vr-optimal`) | [DiscreteTori.lean](Papers/arxiv_2511_10358/DiscreteTori.lean) | `torus_oneDim_observable_iff`, `torus_highDensity_unobservable`, `primeTorus_productConstruct_vanishingDensity`, `Vr`, `support_card_ge_of_mem_Vr`, `productEigenfunc_max_zeroSet_Vr` |
| Appendix A (`lem:app-discrete-LS`, `lem:app-multiplier-cover`, `prop:app-half-thick-some-time`) | [HalfThicknessLS.lean](Papers/arxiv_2511_10358/HalfThicknessLS.lean) | `lpToCircleL2`, `discrete_logvinenko_sereda`, `multiplier_cover_addCircle`, `halfThickZ_observable_free_schrodinger` |
