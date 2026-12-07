# Biobjective optimization with M-convex functions (`arXiv:2507.23423v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ellen H. Fukuda, Satoru Iwata, and Itsuki Nakagawa, *"Biobjective
optimization with M-convex functions"* (`arXiv:2507.23423v2`, *Mathematical Programming*, 2026),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Ellen H. Fukuda, Satoru Iwata, and Itsuki Nakagawa, *"Biobjective optimization with
M-convex functions"* (`arXiv:2507.23423v2`, `main.tex`).

### 1. Post-loop terminal emission in Algorithm 2

- **Source location**: `main.tex`, Section 4, Algorithm 2 (lines 801–827).
- **Note**: In Algorithm 1 (lines 636–652), after the `while` loop terminates at
  $k = \underline{k}$, line 651 explicitly appends the final Pareto optimal value pair
  $\mathcal{X}_{\mathrm{cP}} \leftarrow \mathcal{X}_{\mathrm{cP}} \cup \{(g(x), k)\}$ before
  returning $\mathcal{X}_{\mathrm{cP}}$. In Algorithm 2 (lines 814–825), the
  `while k > \underline{k}` loop terminates as soon as $k$ reaches $\underline{k}$ and immediately
  executes `return \mathcal{X}_{\mathrm{cP}}` without appending $(h(x), \underline{k})$.
  Consequently, the Pareto optimal value $(h(x_{\underline{k}}), \underline{k})$ at the minimum
  slice $\underline{k}$ is omitted from $\mathcal{X}_{\mathrm{cP}}$; in particular, whenever the
  initial minimizer $x$ of $h$ already satisfies $\langle b, x \rangle = \underline{k}$, the
  `while` loop executes zero iterations and Algorithm 2 returns $\varnothing$ even though the
  Pareto optimal value set is nonempty.
- **Formalization repair & counterexample**:
  - In `Papers/arxiv_2507_23423/MBinary.lean`, `MBBTraj.loopEmittedPoints` models the values emitted
    inside the `while k > \underline{k}` loop, while `MBBTraj.emittedPoints` repairs Algorithm 2 by
    defining `traj.loopEmittedPoints ∪ {traj.curr}` (matching line 651 of Algorithm 1).
  - Theorem `Papers.arxiv_2507_23423.algorithm_MBB_loop_incomplete_erratum` in
    `Papers/arxiv_2507_23423/MBinary.lean` constructs an explicit M-convex instance on
    `Fin 1 → ℤ` (`h = indicatorTop {singleVec 0}`, `b = 1`) where `singleVec 0` is Pareto optimal at
    $\underline{k} = 1$, proving `traj.loopEmittedPoints = ∅` while
    `singleVec 0 ∈ traj.emittedPoints`.
  - Theorem `Papers.arxiv_2507_23423.MBBTraj.emittedValues_eq_paretoOptimalValues` proves that
    `traj.emittedValues` coincides with the full Pareto optimal value set of `(MBB)`.

## Source & Attribution

- **Title**: *Biobjective optimization with M-convex functions*
- **Author(s)**: Ellen H. Fukuda, Satoru Iwata, Itsuki Nakagawa
- **Copyright**: Copyright © 2026 Ellen H. Fukuda, Satoru Iwata, Itsuki Nakagawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23423v2 (`arXiv:2507.23423v2`); DOI: https://doi.org/10.1007/s10107-026-02393-7; Mathematical Programming
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, structural lemmas, propositions, theorems, and
algorithmic correctness/completeness guarantees in Sections 2–5 of `arXiv:2507.23423v2` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Reusable library foundations**:
  - `PaperLib/Optimization/Combinatorial/DiscreteConvex.lean`: M-convex and M$^\natural$-convex
    functions and sets on integer lattices `E → ℤ`, effective domains, $\ell_1$-norm exchange
    decrements, linear perturbations, minimizer sets, linear-face restrictions, matroid base
    families, generalized matroids (g-matroids), category cardinal-box g-matroids, and the
    characteristic-vector bridge to M$^\natural$-convex sets.
  - `PaperLib/Optimization/Multiobjective/LexicographicCone.lean`: the real lexicographic cone
    $K_{\mathrm{lex}}^m$, order equivalence with `Pi.Lex`, convexity, pointedness, totality,
    non-openness and non-closedness, coordinate-prefix cylinder decompositions, and cone-ordered
    biobjective $(\mathbb{R}_+, K_{\mathrm{lex}}^m)$ efficiency for strict lexicographic
    $\varepsilon$-constraint scalarization.
- **Paper formalization (`namespace Papers.arxiv_2507_23423`)**:
  - `Papers/arxiv_2507_23423.lean`: top-level module export.
  - `Papers/arxiv_2507_23423/Defs.lean`: binary partitions ($E_0, E_1$), level slices
    ($\mathcal{P}_i, \mathcal{T}_i$), transitions and transition costs, supported Pareto
    efficiency, and lexicographic count slices ($\mathcal{L}_0, \mathcal{L}_k$) with integer box
    bounds.
  - `Papers/arxiv_2507_23423/MnatBinary.lean`: Section 3 (`M^\natural BB`) — nonemptiness of
    intermediate optimal slices, no-transition characterization of $\underline{k}$, minimum
    transition slice preservation and cost monotonicity, Pareto frontier theorems, and soundness,
    completeness, and step count of Algorithm 1 (`M^\natural BB`).
  - `Papers/arxiv_2507_23423/MBinary.lean`: Section 4 (`MBB`) — elimination of the dummy transition
    symbol for M-convex functions, restricted minimum transitions, soundness, completeness, and
    $\{0, 1\}$ support shrinkage of Algorithm 2 (`MBB`), plus a formal counterexample for the
    post-loop emission omission in Algorithm 2 (see `## Formalization Notes`).
  - `Papers/arxiv_2507_23423/MnatLex.lean`: Section 5 (`MLB`) — Pareto optimality under
    $(\mathbb{R}_+, K_{\mathrm{lex}}^m)$ dominance, cylinder partition into box g-matroids,
    smallest-index slice selection, soundness and completeness of Algorithm 3 (`MLB`), and
    concrete non-vacuity witnesses on `Fin 2`.

Running-time bounds expressed in asymptotic big-$\mathcal{O}$ oracle-call notation (such as
$\mathcal{O}(|E|^2 K T_{\mathrm{M}^\natural})$, $\mathcal{O}(r(r^2 + |E|)T_{\mathrm{M}})$, and
$\mathcal{O}(m P T_{\mathrm{VMI}})$) are represented structurally via exact iteration-count and
support-shrinkage theorems (`MnatBBTraj.steps_eq`, `MBBTraj.card_posSupp_add_steps_eq`, and
finite termination of `MLBTraj`).

## Statement Correspondence

| Source Reference (`main.tex`) | Lean Declaration |
|:--- |:--- |
| Section 2.1–2.2 (g-matroids, M / M$^\natural$-convexity) | `DiscreteConvex.IsGMatroid`, `DiscreteConvex.IsMConvex`, `DiscreteConvex.IsMNatConvex`, `DiscreteConvex.IsMNatConvex.add_linear`, `DiscreteConvex.isMNatConvexSet_image_charVec_of_isGMatroid` |
| Section 2.3 (Pareto / supported Pareto optimality) | `Multiobjective.IsBiobjEfficient`, `Multiobjective.IsBiobjWeaklyEfficient`, `Papers.arxiv_2507_23423.IsSupportedBiobjEfficient` |
| Definition 3.1 (transition) | `Papers.arxiv_2507_23423.IsTransition` |
| Definition 3.2 (transition cost & minimum transition) | `Papers.arxiv_2507_23423.transCost`, `Papers.arxiv_2507_23423.IsMinTransition` |
| Lemma 3.3 | `Papers.arxiv_2507_23423.lemma_T_k_nonempty`, `Papers.arxiv_2507_23423.lemma_T_k_nonempty_of_finite` |
| Lemma 3.4 | `Papers.arxiv_2507_23423.lemma_no_transition` |
| Proposition 3.5 | `Papers.arxiv_2507_23423.prop_min_trans` |
| Proposition 3.6 | `Papers.arxiv_2507_23423.prop_min_trans_ineq` |
| Theorem 3.7 | `Papers.arxiv_2507_23423.theorem_Pareto_g` |
| Theorem 3.8 | `Papers.arxiv_2507_23423.theorem_Pareto` |
| Algorithm 1 (M$^\natural$BB) | `Papers.arxiv_2507_23423.MnatBBTraj`, `Papers.arxiv_2507_23423.exists_mnatBBTraj`, `Papers.arxiv_2507_23423.MnatBBTraj.steps_eq`, `Papers.arxiv_2507_23423.MnatBBTraj.emitted_isSupportedBiobjEfficient`, `Papers.arxiv_2507_23423.MnatBBTraj.emittedValues_eq_paretoValues` |
| Proposition 4.1 | `Papers.arxiv_2507_23423.prop_MBB` |
| Algorithm 2 (MBB) | `Papers.arxiv_2507_23423.MBBTraj`, `Papers.arxiv_2507_23423.MBBTraj.isSupportedBiobjEfficient_of_mem_emittedPoints`, `Papers.arxiv_2507_23423.MBBTraj.emittedValues_eq_paretoOptimalValues`, `Papers.arxiv_2507_23423.MBBTraj.card_posSupp_add_steps_eq` |
| Section 5 ($K_{\mathrm{lex}}^m$, $\mathcal{L}_k = \mathcal{I}(\lambda, \xi)$) | `Multiobjective.lexCone`, `Multiobjective.convex_lexCone`, `Multiobjective.pointed_lexCone`, `Multiobjective.total_lexCone`, `Multiobjective.not_isOpen_lexCone`, `Multiobjective.not_isClosed_lexCone`, `Papers.arxiv_2507_23423.lexCylSlice_eq_categoryBoxFamily`, `Papers.arxiv_2507_23423.isGMatroid_lexCylSlice` |
| Theorem 5.1 | `Papers.arxiv_2507_23423.theorem_LexPareto` |
| Algorithm 3 (MLB) | `Papers.arxiv_2507_23423.MLBTraj`, `Papers.arxiv_2507_23423.MLBTraj.isBiobjEfficient`, `Papers.arxiv_2507_23423.MLBTraj.complete`, `Papers.arxiv_2507_23423.exists_mlbTraj_of_isGMatroid` |
