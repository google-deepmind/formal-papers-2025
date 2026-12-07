# Augmentation Algorithms for Integer Programs with Total Variation-like Regularization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in:

> **Dominic Yang, Sven Leyffer, and Miles Bakenhus**, *"Augmentation Algorithms for Integer Programs with Total Variation-like Regularization"*, `arXiv:2508.05822v2` (`2025-08-20`), https://arxiv.org/abs/2508.05822.

## Source & Attribution

- **Title**: Augmentation Algorithms for Integer Programs with Total Variation-like Regularization
- **Authors / Creators**: Dominic Yang (MCS Division, Argonne National Laboratory), Sven Leyffer (MCS Division, Argonne National Laboratory), and Miles Bakenhus (Department of Applied Mathematics, Illinois Institute of Technology)
- **Source**: `arXiv:2508.05822v2` (`2025-08-20` release) — https://arxiv.org/abs/2508.05822
- **Copyright & Retained Government Notice**: Copyright © 2025 Dominic Yang, Sven Leyffer, Miles Bakenhus. Retained manuscript notice from the source TeX:
  > The submitted manuscript has been created by UChicago Argonne, LLC, Operator of Argonne National Laboratory (“Argonne”). Argonne, a U.S. Department of Energy Office of Science laboratory, is operated under Contract No. DE-AC02-06CH11357. The U.S. Government retains for itself, and others acting on its behalf, a paid-up nonexclusive, irrevocable worldwide license in said article to reproduce, prepare derivative works, distribute copies to the public, and perform publicly and display publicly, by or on behalf of the Government. The Department of Energy will provide public access to these results of federally sponsored research in accordance with the DOE Public Access Plan. http://energy.gov/downloads/doe-public-access-plan.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0, the source work and this adaptation are provided "as-is" and "as-available", without warranties of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv_2508_05822/`, the umbrella module `Papers/arxiv_2508_05822.lean`, and this companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:2508.05822v2`.
- **Non-Endorsement Notice**: Nothing in this repository implies endorsement by the original authors, UChicago Argonne, LLC / Argonne National Laboratory, Illinois Institute of Technology, the U.S. Department of Energy / U.S. Government, or arXiv.

## Formalization Notes

Two minor statement discrepancies in `CoAP_submission.tex` (`arXiv:2508.05822v2`) are resolved with concrete counterexamples on loopless weakly connected grid digraphs and sharp repaired theorems under standard Lean axioms:

1. **Remark 1 (`\label{rmk:verts-are-integral}`, Section 2.2, `CoAP_submission.tex:446`, `arXiv:2508.05822v2`)**:
   The compiled statement reads *"The vertices of $\mathcal{P}_{A_{TV}}$ are integral; and for $(x, a) \in \mathcal{P}_{A_{TV}}$, $x \in \{0, Q\}^{\mathcal{V}}$."* Without restricting the second clause to *vertices* (extreme points) of $\mathcal{P}_{A_{TV}}$, interior fractional points (e.g. $x_v = 1/2$ for $Q = 1$) and interior integral points (e.g. $x_v = 1$ for $Q = 2$) belong to $\mathcal{P}_{A_{TV}}$ with $x_v \notin \{0, Q\}$ (`Papers.arxiv_2508_05822.exists_mem_tvRelaxationPolytope_not_zero_or_Q` on `gridDigraph 1 2`). Restricting to extreme points makes the characterization exact: `Papers.arxiv_2508_05822.mem_extremePoints_tvRelaxationPolytope_iff`, `Papers.arxiv_2508_05822.extremePoints_tvRelaxationPolytope_subset_intPoints`, and `Papers.arxiv_2508_05822.mem_zero_or_Q_of_mem_extremePoints_tvRelaxationPolytope` (and analogously `Papers.arxiv_2508_05822.mem_extremePoints_tvSplitPolyhedron_iff` / `Papers.arxiv_2508_05822.extremePoints_tvSplitPolyhedron_subset_intPoints` for $\mathcal{P}_{A_{TV}'}$).
2. **Section 2.4.1 fiber count (`CoAP_submission.tex:642`, preceding `\label{thm:alt-graver-basis}`, `arXiv:2508.05822v2`)**:
   The compiled statement reads *"Given $S, E^+, E^-$, we denote the corresponding Graver move by $z_{S, E^+, E^-}$. For each connected $S \subset V$, there are $2^{|S|}$ such moves."* Because the moves $z_{S, E^+, E^-}$ in $\mathfrak{G}_2$ are parameterized by bipartitions $\delta(S) = E^+ \cup E^-$ ($E^+ \cap E^- = \emptyset$) of the cut boundary $\delta(S) = \delta^+(S) \cup \delta^-(S)$ rather than subsets of $S$, the exact fiber cardinality is $2^{|\delta(S)|}$ (`Papers.arxiv_2508_05822.ncard_tvSplitConnectedMove_fiber`). On `gridDigraph 2 2`, the corner singleton $S = \{(0, 0)\}$ has $|S| = 1$ and $|\delta(S)| = 2$, yielding $2^{|\delta(S)|} = 4 \ne 2 = 2^{|S|}$ (`Papers.arxiv_2508_05822.grid2x2_corner_splitGraver_fiber_ne_two_pow_card`).

## Scope & Foundations

- **Formalized mathematical scope**: All mathematical definitions, problem formulations, remarks, lemmas, propositions, theorems, and corollaries of **Sections 1–3** of `CoAP_submission.tex` (`arXiv:2508.05822v2`) are formalized inside `namespace Papers.arxiv_2508_05822` on canonical directed-graph (`Digraph V`), integer-matrix, and convex-polyhedral carriers, and jointly instantiated on non-degenerate two-dimensional grid digraphs (`gridDigraph 2 2`).
- **Empirical sections**: **Section 4** (*Computational Experiments*) and **Appendix A** (*Additional Experimental Results*) report empirical runtime and MIP-gap benchmarks comparing randomized trials against CPLEX on six test images and trust-region instances, and contain no formal mathematical theorems.
- **Statement discrepancies**: Two minor wording/exponent discrepancies in Remark 1 (Section 2.2) and Section 2.4.1 are documented with Lean counterexamples and sharp repaired theorems under `## Formalization Notes` above.

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module |
| :--- | :--- | :--- |
| Section 1 | General separable convex TV-regularized integer program `(1)`–`(2)`, image reconstruction `(3)`–`(4)`, $\ell_1$-trust-region subproblem `(5)`, grid digraphs, directed cuts $\delta^\pm(S), \delta(S)$, characteristic vectors $\chi_S$, induced weak connectivity, constraint matrices $A_{\mathrm{TV}}, A_{\mathrm{TV}}'$ and relaxation polyhedra definitions | `Papers/arxiv_2508_05822/Defs.lean` |
| Section 2.1 & Section 2.2 | Conformal partial order $\sqsubseteq$, Definition 1 (Graver basis $\mathfrak{G}_A$), Graver augmentation subproblem `(6)` & Algorithm 2 global convergence, total unimodularity and row independence of $A_{\mathrm{TV}}, A_{\mathrm{TV}}'$, Remark 1 (vertex integrality and $\{0, Q\}^{\mathcal{V}}$ characterization of $\mathcal{P}_{A_{\mathrm{TV}}}, \mathcal{P}_{A_{\mathrm{TV}}'}$ + interior counterexample), Remark 2 (edge-Graver multiplicity) | `PaperLib/Optimization/IntegerProgramming/GraverBasis.lean`, `PaperLib/Optimization/IntegerProgramming/GraverEdges.lean`, `Papers/arxiv_2508_05822/PolyhedralStructure.lean` |
| Section 1 & Section 2.3 | Lifted problem `(7)` and Algorithm 2 (`tvGraverAugment`), Lemma 2, Theorem 1 ($\mathfrak{G}_{A_{\mathrm{TV}}}$ characterization), Corollary 3 (connected-subgraph optimality certificate), Theorem 4 (finite global convergence of Algorithm 1), Corollary 5 (connected-subgraph augmentation variant), Corollary 6 (edges of $\mathcal{P}_{A_{\mathrm{TV}}}$) | `Papers/arxiv_2508_05822/GraverStructure.lean` |
| Section 2.4 | Split total variation formulation `(9)`–`(10)` ($A_{\mathrm{TV}}' = [B \;\; -I \;\; I]$), Lemma 7, Theorem 8 ($\mathfrak{G}_{A_{\mathrm{TV}}'} = \mathfrak{G}_1 \cup \mathfrak{G}_2$), $2^{|\delta(S)|}$ fiber count, and edge-Graver multiplicity for $\mathcal{P}_{A_{\mathrm{TV}}'}$ | `Papers/arxiv_2508_05822/SplitGraver.lean` |
| Section 2.5 | Up and down augmentation subproblems `(11)`–`(12)`, convexity inequality `(13)` ($\Delta^+ G_{uv} + \Delta^- G_{uv} \ge 0$), complementarity enforcement, LP-relaxation binary exactness | `Papers/arxiv_2508_05822/AugmentationSubproblems.lean` |
| Section 3.1 | Local $\mathfrak{G}_{A_{\mathrm{TV}}}$-optimality, Proposition 9 ($\mathfrak{G}_{A_{\mathrm{TV}}}$-optimality implies 1-optimality), non-2-optimality witness, Proposition 10 (monotone feasible Graver trajectories from minimal-budget points), $2 \times 2$ grid fiber counterexample and joint non-vacuity | `Papers/arxiv_2508_05822/LocalGraverOpt.lean` |
| Section 3.2 | Basic solutions of `(9)`, Proposition 11 (rooted spanning forest characterization of bases) | `Papers/arxiv_2508_05822/ForestBasis.lean` |
| Section 3.2 & Section 3.3 | Converse rooted spanning forest & singleton-forest initialization, subtree budget changes `(15)`, pivot efficiency weights `(16)` | `Papers/arxiv_2508_05822/ForestConverse.lean` |
| Section 3.1 & Section 3.3 | Integer $\ell_1$ distance, $k$-optimality, 2-opt polishing (`Polish2Opt` in Algorithm 4), minimal-budget initialization, penalized formulation `(17)`, Proposition 12 (conditional $p$-approximation bound), floor/ceiling rounding of continuous relaxations | `Papers/arxiv_2508_05822/PenaltyPolishing.lean` |
