# Extension and Rigidity of Perrin's Lower Bound Estimate for Steklov Eigenvalues on Graphs (`arXiv:2504.07361v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Yongjie Shi and Chengjie Yu,
*Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs*
(`arXiv:2504.07361v1`, `2025-04-10`).

## Formalization Notes

None.

All definitions, identities, theorems, and converse remarks in `main.tex` (`arXiv:2504.07361v1`, `2025-04-10`) hold under the paper's standing assumptions and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without modification or extra axioms.

Formalization note on routine domain guards:
- In the real-valued eigenvalue bounds (`Papers.arxiv_2504_07361.WeightedBoundaryGraph.perrin_general_lower_bound`, `perrin_weighted_lower_bound`, `perrin_unit_lower_bound`, and `perrin_general_rigidity`), the boundary cardinality condition `2 ≤ W.boundary.ncard` ensures that the second Steklov eigenvalue `W.steklovEigenvalueFin hconn ⟨1, hB⟩` lies in the finite spectrum of $\Lambda : \mathbb{R}^B \to \mathbb{R}^B$ and that the real denominators $(V_B - m_0)^2 d_B$, $d_B V_B$, and $(|B| - 1)^2 d_B$ are strictly positive. Alongside these real-valued statements, `perrin_general_lower_bound_ennreal` formalizes the extended-real convention $\sigma_i = +\infty$ for $i > |B|$ (`main.tex`, lines 256 and 264) unconditionally for arbitrary boundary subsets $B \subseteq V$, and `perrin_general_rigidity_ennreal` states the rigidity theorem under finiteness of $\sigma_2$ (`W.steklovEigenvalue hconn 2 ≠ ⊤`).

## Source & Attribution

- **Title**: Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on
  graphs
- **Authors**: Yongjie Shi and Chengjie Yu
- **Copyright**: Copyright © 2025 Yongjie Shi and Chengjie Yu (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2504.07361> (`arXiv:2504.07361v1`, `2025-04-10`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2504_07361/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv_2504_07361.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating all mathematical definitions, discrete Steklov operator and
  spectral constructions, eigenvalue lower bounds, comb rigidity characterizations, and sharpness
  examples into Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2504_07361.lean`](Papers/arxiv_2504_07361/)
  (`'Papers.arxiv_2504_07361'`, all declarations in `namespace Papers.arxiv_2504_07361`).
- Every definition, identity, theorem, and converse remark in
  `main.tex` (lines 1–369 up to `\end{document}`) is formalized
  completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  extra axioms and zero `sorry`s:
  1. **General Weighted Lower Bound**: For every connected finite weighted
     graph with boundary $(G, B, m, w)$,
     $$\sigma_2 \ge \frac{w_0 V_B}{(V_B - m_0)^2 d_B},$$
     proved both in $\mathbb{R}$ for $2 \le |B|$ (`perrin_general_lower_bound`) and unconditionally
     in $[0, +\infty]$ (`perrin_general_lower_bound_ennreal`) under the convention $\sigma_i = +\infty$
     when $i > |B|$.
  2. **Comparison & Perrin's Unit/Weighted Bounds**:
     Strict dominance $\frac{w_0 V_B}{(V_B - m_0)^2 d_B} > \frac{w_0}{d_B V_B}$ for all $2 \le |B|$
     (`perrin_weak_bound_lt_general_bound`), establishing Perrin's weighted estimate
     (`perrin_weighted_lower_bound`) with strict inequality (`perrin_weighted_strict_lower_bound`)
     and recovering Perrin's unit-weight estimate $\sigma_2 \ge \frac{|B|}{(|B| - 1)^2 d_B}$ and
     equality consequence $|B| = 2$ (`perrin_unit_lower_bound`, `perrin_unit_eq_imp_ncard_eq_two`)
     without assuming $E(B, B) = \emptyset$.
  3. **Comb Rigidity & Converse Equivalence (`\label{thm-Pe-r}`, line 172)**: Full characterization
     showing $\sigma_2 = \frac{w_0 V_B}{(V_B - m_0)^2 d_B}$ holds if and only if $|B| = 2$ with
     $m_x = m_0$ on $B$, there is a unique simple path $P$ between the two boundary vertices (of
     length $d_B$ with edge weights $w_0$), and $G$ is a comb over $P$ (`perrin_general_rigidity`,
     `perrin_general_eq_of_comb`, `perrin_general_eq_iff`).
  4. **Concrete Sharpness & Non-Vacuity Families**: Exact equality on unit-weight path graphs
     `pathGraph (n + 2)` with endpoint boundaries for all $n \in \mathbb{N}$
     (`perrin_unit_eq_pathEndpointBoundaryGraph`), exact equality on a 4-vertex non-path comb graph
     with a pendant tooth and non-constant vertex and edge weights
     (`perrin_general_eq_pendantCombBoundaryGraph`), and strict inequality on $K_3$ with full
     non-independent boundary $B = V$ (`perrin_general_lt_completeThreeFullBoundary`).

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_2504_07361`) |
|:--- |:--- |:--- |
| [`Comb.lean`](Papers/arxiv_2504_07361/Comb.lean) | Section 2, Definition 2.2 (`\label{def-comb}`, lines 258–261) & Section 3 (`lines 322–329`) | `combTooth`, `IsComb`, `IsComb.existsUnique_mem_combTooth`, `IsComb.spineProjection`, `isComb_of_injOn_of_adj_not_mem_edgeSet`, `IsComb.eq_of_isPath`, `IsComb.eq_toSubgraph_of_isPath`, `IsComb.dist_eq_length`, `isComb_toSubgraph_of_isTree` |
| [`Defs.lean`](Papers/arxiv_2504_07361/Defs.lean) | Section 2, Definition 2.1 (`lines 180–208`) | `WeightedBoundaryGraph`, `WeightedBoundaryGraph.interior`, `WeightedBoundaryGraph.IsUnitWeight`, `unitBoundaryGraph`, `WeightedBoundaryGraph.weight`, `WeightedBoundaryGraph.ZeroForms`, `WeightedBoundaryGraph.OneForms`, `WeightedBoundaryGraph.BoundarySpace`, `WeightedBoundaryGraph.differential` |
| [`WeightedBoundaryGraph.lean`](Papers/arxiv_2504_07361/WeightedBoundaryGraph.lean) | Section 1 invariants (`lines 133–158`) & Section 2 (`lines 197–221`) | `WeightedBoundaryGraph.boundaryVolume`, `WeightedBoundaryGraph.minEdgeWeight`, `WeightedBoundaryGraph.minBoundaryMeasure`, `WeightedBoundaryGraph.boundaryDiam`, `WeightedBoundaryGraph.codifferential`, `WeightedBoundaryGraph.laplacian`, `WeightedBoundaryGraph.inner_laplacian_left` |
| [`HarmonicExtension.lean`](Papers/arxiv_2504_07361/HarmonicExtension.lean) | Section 2 (`lines 213–241`) | `WeightedBoundaryGraph.normalDeriv`, `WeightedBoundaryGraph.green_formula`, `WeightedBoundaryGraph.normalDeriv_eq_sum_interior_of_isIndepSet`, `WeightedBoundaryGraph.IsHarmonicExtension`, `WeightedBoundaryGraph.existsUnique_isHarmonicExtension`, `WeightedBoundaryGraph.harmonicExtension` |
| [`SteklovSpectrum.lean`](Papers/arxiv_2504_07361/SteklovSpectrum.lean) | Section 2 (`lines 242–257`) | `WeightedBoundaryGraph.steklovOp`, `WeightedBoundaryGraph.inner_steklovOp_eq_inner_differential`, `WeightedBoundaryGraph.isSymmetric_steklovOp`, `WeightedBoundaryGraph.steklovEigenvalueFin`, `WeightedBoundaryGraph.steklovEigenvalue`, `WeightedBoundaryGraph.steklovEigenvalueFin_zero`, `WeightedBoundaryGraph.steklovEigenvalueFin_one_pos`, `WeightedBoundaryGraph.steklovEigenvalueFin_one_le_rayleigh`, `WeightedBoundaryGraph.isLeast_rayleigh_secondSteklov` |
| [`CombHarmonic.lean`](Papers/arxiv_2504_07361/CombHarmonic.lean) | Section 1 (`line 172`) & Section 2 (`lines 258–261`) | `WeightedBoundaryGraph.combPathBoundaryFun`, `WeightedBoundaryGraph.combPathPotential`, `WeightedBoundaryGraph.isHarmonicExtension_combPathPotential`, `WeightedBoundaryGraph.steklovEigenvalueFin_one_of_isComb` |
| [`CombExamples.lean`](Papers/arxiv_2504_07361/CombExamples.lean) | Section 1 (`lines 138, 172, 174`) | `pathEndpointBoundaryGraph`, `pathGraphSpineWalk`, `pendantCombBoundaryGraph`, `pendantCombSpineWalk`, `completeThreeFullBoundary` |
| [`EigenfunctionOscillation.lean`](Papers/arxiv_2504_07361/EigenfunctionOscillation.lean) | Section 3 (`lines 266–296, 330–339`) | `WeightedBoundaryGraph.exists_signed_eigenfunction_extrema`, `WeightedBoundaryGraph.one_div_sqrt_boundaryVolume_le_of_abs_le`, `WeightedBoundaryGraph.min_boundary_chain_le`, `WeightedBoundaryGraph.sqrt_boundaryVolume_div_le_sub`, `WeightedBoundaryGraph.ncard_eq_two_of_sub_eq_sqrt_boundaryVolume_div` |
| [`PerrinBounds.lean`](Papers/arxiv_2504_07361/PerrinBounds.lean) | Section 1 (`lines 126–160`) & Section 3 (`lines 297–311`) | `WeightedBoundaryGraph.sub_sq_div_length_le_sum_sq`, `WeightedBoundaryGraph.sum_path_energy_le_inner_differential`, `WeightedBoundaryGraph.perrin_general_lower_bound`, `WeightedBoundaryGraph.perrin_general_lower_bound_ennreal`, `WeightedBoundaryGraph.perrin_weak_bound_lt_general_bound`, `WeightedBoundaryGraph.perrin_weighted_lower_bound`, `WeightedBoundaryGraph.perrin_weighted_strict_lower_bound`, `WeightedBoundaryGraph.perrin_unit_lower_bound`, `perrin_unitBoundaryGraph_lower_bound` |
| [`PerrinRigidity.lean`](Papers/arxiv_2504_07361/PerrinRigidity.lean) | Section 1 (`lines 136–138, 162–175`) & Section 3 (`lines 313–340`) | `WeightedBoundaryGraph.perrin_general_rigidity`, `WeightedBoundaryGraph.perrin_general_rigidity_ennreal`, `WeightedBoundaryGraph.perrin_general_eq_of_comb`, `WeightedBoundaryGraph.perrin_general_eq_iff`, `WeightedBoundaryGraph.perrin_unit_eq_imp_ncard_eq_two`, `perrin_unit_eq_pathEndpointBoundaryGraph`, `perrin_general_eq_pendantCombBoundaryGraph`, `perrin_general_lt_completeThreeFullBoundary` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2504_07361'
lake exe axioms --module 'Papers.arxiv_2504_07361'
```
