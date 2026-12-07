# Formalization of `arXiv:2507.16297v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor typographical discrepancies in Dietmar Ferger, *"Epi-convergence in distribution of normal integrands with applications to sets of epsilon-optimal solutions"* (`arXiv:2507.16297v1`, `Epi_convergence_in_distribution.tex`) were identified and repaired during formalization:

1. **Section 2, proof of Theorem 1, lines 256 and 290 of `Epi_convergence_in_distribution.tex` (`arXiv:2507.16297v1`)**:
   - **Note**:
     - Line 256 writes that the hitting sets $\mathcal{H}(\overline{B}(x, r + s))$ ($s > 0$) are pairwise disjoint, whereas in fact their Fell boundaries $\partial_F \mathcal{H}(\overline{B}(x, r + s)) = \mathcal{H}(\overline{B}(x, r + s)) \setminus \mathcal{H}((\overline{B}(x, r + s))^0)$ (in Lean: `chabautyHit (closedBall x (r + s)) \ chabautyHit (interior (closedBall x (r + s)))`, matching Remark 2 and `frontier_chabautyHit_eq`) are pairwise disjoint (since $\overline{B}(x, r + s_1) \subseteq B(x, r + s_2) \subseteq (\overline{B}(x, r + s_2))^0$ for $0 < s_1 < s_2$, while $\mathcal{H}(\overline{B}(x, r + s_1)) \subseteq \mathcal{H}(\overline{B}(x, r + s_2))$).
     - Line 290 indexes the countable base in Section 2 by $m \in \mathbb{N}$ ($m \ge 1$) instead of $m \in \mathbb{N}_0$ ($m \ge 0$), omitting the empty intersection ($m = 0$) needed to cover the full space $E \in \mathcal{F}$ when $E$ is nonempty (since $E$ intersects every open ball $B(x_i, r_i)$).
   - **Formalization**:
     - Counterexample for line 256 hitting-set non-disjointness: `Papers.arxiv_2507_16297.ChabautyCloseds.not_disjoint_chabautyHit_closedBall` in `Papers/arxiv_2507_16297/FellTopology.lean`.
     - Counterexample for $m \ge 1$ excluding $E \in \mathcal{F}$: `Papers.arxiv_2507_16297.ChabautyCloseds.not_mem_countableBaseSet_pos_top` in `Papers/arxiv_2507_16297/FellTopology.lean`.
     - Repaired disjoint-boundary argument and $m \in \mathbb{N}_0$ basis theorem: `Papers.arxiv_2507_16297.ChabautyCloseds.disjoint_frontier_chabautyHit_closedBall` and `Papers.arxiv_2507_16297.ChabautyCloseds.isTopologicalBasis_countableBaseSet` in `Papers/arxiv_2507_16297/FellTopology.lean`.

2. **Section 3, Lemma 1, lines 383–387 of `Epi_convergence_in_distribution.tex` (`arXiv:2507.16297v1`)**:
   - **Note**:
     - The two `limsup` inequalities of Lemma 1 (for $\bigcap_{j=1}^m \{I_{K_j} \le a_j\}$ and $\bigcap_{j=1}^m \{I_{G_j} \ge a_j\}$) are printed with $\ge$ instead of $\le$:
       $$\limsup_{\alpha} P_{\alpha}\!\left(\bigcap_{j=1}^m \{I_{K_j} \le a_j\}\right) \ge P\!\left(\bigcap_{j=1}^m \{I_{K_j} \le a_j\}\right), \qquad \limsup_{\alpha} P_{\alpha}\!\left(\bigcap_{j=1}^m \{I_{G_j} \ge a_j\}\right) \ge P\!\left(\bigcap_{j=1}^m \{I_{G_j} \ge a_j\}\right),$$
       whereas the upper Portmanteau bound on closed sets is $\limsup \le$ (as used in the proof of Proposition 2 on line 414).
   - **Formalization**:
     - Counterexamples on $\mathbb{R}$ refuting the $\ge$ direction: `Papers.arxiv_2507_16297.not_limsup_ge_infOnSet_le_witness` and `Papers.arxiv_2507_16297.not_limsup_ge_le_infOnSet_witness` in `Papers/arxiv_2507_16297/EpiWeak.lean`.
     - Proved $\le$ inequalities: `Papers.arxiv_2507_16297.tendstoTopsoe_limsup_iInter_infOnSet_le_le` and `Papers.arxiv_2507_16297.tendstoTopsoe_limsup_iInter_le_infOnSet_le` in `Papers/arxiv_2507_16297/EpiWeak.lean`.

3. **Section 4, Theorem 7 and Remark 5, lines 697–715 of `Epi_convergence_in_distribution.tex` (`arXiv:2507.16297v1`)**:
   - **Note**: The source paper indexes nets by a directed set $(A, \le)$ (which is nonempty in standard mathematical convention), whereas Lean's arbitrary filter `l : Filter ι` includes the vacuous bottom filter `⊥` (for which `l.liminf _ = ⊤` makes convergence and tightness hold vacuously even when `Argmin(Z₀) = ∅`).
   - **Formalization**: `Papers.arxiv_2507_16297.capacityFunctional_univ_eq_one_of_tight_selection` (Remark 5) and `Papers.arxiv_2507_16297.tendstoInDistribution_selection_of_subset_singleton` (Theorem 7, second assertion) in `Papers/arxiv_2507_16297/OptimalSolutions.lean` explicitly record the standard non-vacuity guard `[Filter.NeBot l]`.

## Source & Attribution

- **Title**: *Epi-convergence in distribution of normal integrands with applications to sets of epsilon-optimal solutions*
- **Author(s)**: Dietmar Ferger
- **Copyright**: Copyright © 2025 Dietmar Ferger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16297 (`arXiv:2507.16297v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks of Dietmar Ferger, *"Epi-convergence in distribution of normal integrands with applications to sets of epsilon-optimal solutions"* (`arXiv:2507.16297v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) building on `Mathlib`, `TauCeti`, and `PaperLib`:

- **Topological and metric foundations**:
  - `PaperLib/Topology/ProperMetric/Vaughan.lean`: Vaughan's proper metric theorem, constructing an explicit compatible proper metric on any locally compact, Hausdorff, second-countable space (`TopologicalSpace.vaughanMetricSpace`, `TopologicalSpace.properSpace_vaughanMetricSpace`).
  - `Papers/arxiv_2507_16297/TopsoeWeak.lean`: Topsøe weak convergence of nets of probability measures on general topological spaces (`TendstoTopsoe`, `TendstoInDistributionTopsoe`), equivalence with classical `ProbabilityMeasure` convergence on metrizable spaces, continuous mapping theorem for measurable functions, and product convergence under independence or almost-surely constant limits.
- **Space of lower semicontinuous functions & Fell hyperspace (Section 2)**:
  - `Papers/arxiv_2507_16297/EpiSpace.lean`: Extended-real lower semicontinuous functions `EpiLSC E` equipped with the Attouch–Wets / Fell epigraph topology (`attouchHomeomorph`), compactness, Hausdorffness, second countability, Polish structure, equivalence of sequential convergence with $\Gamma$-convergence (`TauCeti.TendstoGamma`), and normal integrands (`IsNormalIntegrand`).
  - `Papers/arxiv_2507_16297/UpperFell.lean`: The upper-Fell topology $\tau_{uF}$ on `ChabautyCloseds E`, second countability, Borel equivalence with the full Fell topology $\tau_F$, Painlevé–Kuratowski sequential convergence characterization, and the lifting theorem (`tendsto_of_tendstoTopsoe_upperFell_of_tight_of_subsingleton`) from $\tau_{uF}$-weak convergence to $\tau_F$-weak convergence under asymptotic tightness and almost-sure singleton/empty limits (Ferger 2024, Theorem 2.9).
  - `Papers/arxiv_2507_16297/FellTopology.lean`: Continuity sets (`IsContinuitySet`), countable union-of-balls determining classes (`ballUnionClass`), and the finite-dimensional hitting-probability convergence criterion in `(ChabautyCloseds E, τ_F)` (Theorem 1), extended via Vaughan's metric to any locally compact, Hausdorff, second-countable space.
- **Epi-convergence in distribution of normal integrands (Section 3 & Appendix)**:
  - `Papers/arxiv_2507_16297/EpiWeak.lean`: Appendix Lemma 2 (`isContinuitySet_map_toChabautyEpigraph_closedBall_iff`), Portmanteau inequalities for epi-convergence in distribution (Lemma 1), necessary and sufficient finite-dimensional infimum criteria (Proposition 2 and Theorem 3, stating the right-hand side directly with `interior (closedBall ...)` as in the paper and accompanied by `measure_iInter_closedBall_le_eq_interior` and `measure_iInter_gt_closedBall_eq_interior`) both on proper metric spaces and on locally compact, Hausdorff, second-countable spaces, Remark 1 on epigraph convergence in distribution, and Remark 2 on closed-ball interiors.
- **$\epsilon$-Optimal solution sets and measurable selections (Section 4)**:
  - `Papers/arxiv_2507_16297/OptimalSolutions.lean`: Sets of $\epsilon$-optimal solutions $A(f, \epsilon)$ and $\mathrm{Argmin}(f)$, Painlevé–Kuratowski outer-limit inclusion (Proposition 4), the left-order topology $\mathcal{T}$ on $\mathbb{R}_+$, continuity and random closed set measurability of $A$ (Corollaries 1 and 2), upper-Fell and Fell convergence in distribution of $A(Z_\alpha, \epsilon_\alpha)$ and $\mathrm{Argmin}(Z_\alpha)$ (Theorems 5 and 6, Corollary 3, Remark 3), and measurable selections with Choquet capacity Portmanteau bounds (Theorem 7, Remarks 4 and 5), together with a concrete convergence example on $\mathbb{R}$.

## Module Map

- `Papers/arxiv_2507_16297/TopsoeWeak.lean` — Topsøe weak convergence on general topological spaces and net Slutsky/independence results.
- `Papers/arxiv_2507_16297/EpiSpace.lean` — `EpiLSC E`, Attouch–Wets homeomorphism into `ChabautyCloseds (E × ℝ)`, Polish structure, $\Gamma$-convergence, and normal integrands.
- `Papers/arxiv_2507_16297/UpperFell.lean` — Upper-Fell topology $\tau_{uF}$ on `ChabautyCloseds E`, Borel structure, and Ferger (2024) Theorem 2.9 ($\tau_{uF} \to \tau_F$ weak convergence).
- `Papers/arxiv_2507_16297/FellTopology.lean` — Continuity sets, union-of-balls determining class, and Theorem 1 (Fell weak convergence criterion).
- `Papers/arxiv_2507_16297/EpiWeak.lean` — Appendix Lemma 2, Lemma 1 Portmanteau bounds, Proposition 2, Theorem 3 (epi-convergence in distribution), and Remarks 1 and 2.
- `Papers/arxiv_2507_16297/OptimalSolutions.lean` — $\epsilon$-optimal solutions $A(f, \epsilon)$, Proposition 4, left-order topology, Corollaries 1–3, Theorems 5–7, Remarks 3–5, and concrete convergence example on $\mathbb{R}$.
