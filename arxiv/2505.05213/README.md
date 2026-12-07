# Formalization of *Overlapping Biclustering* (`arXiv:2505.05213`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Matthias Bentert, Pål Grønås Drange, and Erlend Haugen,
*Overlapping Biclustering* (`arXiv:2505.05213`), proving all structural lemmas, reduction rules,
combinatorial kernel bounds, the linear-time Word-RAM kernelization algorithm (Theorem 1), and the
`O(k^(11k) + n + m)` Word-RAM fixed-parameter tractable algorithms for both **Bicluster Editing
with Vertex Splitting (BEVS)** and **Bicluster Editing with One-Sided Vertex Splitting (BEOVS)**
(Theorem 2) unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Overlapping Biclustering*
- **Author(s)**: Matthias Bentert, Pål Grønås Drange, Erlend Haugen
- **Copyright**: Copyright © 2025 Matthias Bentert, Pål Grønås Drange, Erlend Haugen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.05213 (`arXiv:2505.05213v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every compiled definition, lemma, reduction rule, theorem, and concrete counterexample/figure from
`main.tex` is formalized in `namespace Papers.arxiv_2505_05213`
and re-exported by `Papers/arxiv_2505_05213.lean`. Two minor boundary/formulation refinements
discovered during formalization are documented in [Formalization Notes](#formalization-notes) with
compiling witnesses.

Upstream library carriers and theorems reused directly:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.Connected`,
  `SimpleGraph.ConnectedComponent`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `Finset`,
  `Fintype`, `Nat.card`.
- **PaperLib**: `PaperLib.SimpleGraph.IsCograph`, `PaperLib.SimpleGraph.isCograph_iff`,
  `PaperLib.SimpleGraph.isCograph_iff_forall_four`
  (`PaperLib.Combinatorics.StructuralDecomposition.Cograph`), and
  `PaperLib.SimpleGraph.IsFalseTwin`
  (`PaperLib.Combinatorics.StructuralDecomposition.Twin`).
- **CslibFrontier**: `Cslib.WordRAM` exact-basis Word-RAM model (`Program`, `Basis.exact`,
  `Executes`, `Program.DecidesInTime`, `Program.ComputesListInTime`, `UniformDecidableInTime`,
  `UniformDecidableInTimeLogWord`, `UniformComputableListInPolyTime`, `InputAdmissible`,
  `logWidth`) and realization framework (`Memory.Prog`, `Memory.State`, `memoryCost`, `Realizes`,
  `iterate`, `boundedWhile`, `realize`).

## Claim-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2505_05213.*`) | Module |
| :--- | :--- | :--- |
| Bipartite graphs, bicliques, bicluster graphs (`C₃`/`P₄`-free) (`main.tex:294-301`) | `IsBipartitePartition`, `IsBiclique`, `IsBiclusterGraph`, `isBiclusterGraph_iff_c3_p4_free`, `BicliqueDecomp` | `Defs.lean` |
| Inclusive vertex splitting, BEVS & BEOVS (`main.tex:229-250, 302-304`) | `SplitMode`, `GraphState`, `EditOp`, `EditOp.Valid`, `applyOp`, `applySeq`, `IsSolution`, `IsYesInstance`, `IsBEVSYes`, `IsBEOVSYes` | `Defs.lean` |
| Critical independent sets (CIS) & quotient graph $\mathcal{I}$ (`main.tex:305-315`) | `cisSetoid`, `cisSetoid_iff_eq_or_isFalseTwin`, `CIS`, `toCIS`, `CIS.carrier`, `cisQuotient` | `Defs.lean` |
| **Lemma 1** (`\label{lem:noconversion}`, `main.tex:362-366`) | `lem_noconversion` | `Structural.lean` |
| **Lemma 2** (`\label{lem:cis}`, `main.tex:396-401`) | `lem_cis`, `exists_cisUniform_assign_le`, `isYesInstance_iff_exists_assign` (see Formalization Note 2) | `RealizeAssign.lean` |
| **Reduction rule 1** (`\label{red:1}`, `main.tex:525-528`) | `isIsolatedCIS`, `isIsolatedEdgeCIS`, `survivesRule1`, `rule1Graph`, `rule1_safe` | `Kernel.lean` |
| **Reduction rule 2** (`\label{red:2}`, `main.tex:533-536`) | `rule2_truncate_safe`, `rule2_step_left_safe`, `rule2_step_right_safe` | `Kernel.lean` |
| Kernel size bounds (`≤ 6k` CISs, `≤ 6k(k+1)` vertices; `main.tex:541-594`) | `exists_cisUniform_assign_fin_two_mul`, `card_cis_le_six_mul`, `card_verts_le_six_mul` | `Kernel.lean` |
| **Theorem 1** (`\label{thm:kernel}`, `main.tex:513-517`): `O(n + m)` Word-RAM kernel | `kernelMap`, `kernelProg`, `kernelProg_spec_and_cost`, `thm_kernel_wordRAM`, `thm_kernel_uniformPolyTime` (see Formalization Note 1) | `WordRAM/KernelProg.lean`, `WordRAM/KernelSpec.lean` |
| FPT quotient-graph witness & arithmetic bound (`main.tex:629-674`) | `FPTQuotient`, `ValidColoring`, `fptInBiq`, `fptMatrixCost`, `HasFPTWitness`, `isYesInstance_iff_hasFPTWitness`, `fpt_arith_bound` | `FPTCombinatorics.lean` |
| **Theorem 2** (`main.tex:626-628`): `O(k^(11k) + n + m)` Word-RAM FPT algorithm | `fptProg`, `fptProg_spec_and_cost`, `BipartiteInstance.Yes`, `thm_fpt_wordRAM`, `uniformDecidableInTime_bevs`, `uniformDecidableInTime_beovs`, `uniformDecidableInTimeLogWord_bevs`, `uniformDecidableInTimeLogWord_beovs` | `WordRAM/FptProg.lean`, `WordRAM/FptSpec.lean` |
| **Figure 1** (`\label{fig:splitting-example}`, `main.tex:173-227`) | `fig1G`, `fig1_witness` | `Witnesses.lean` |
| **Figure 3a** (`\label{fig:counterexample}`, `main.tex:446-463`) | `fig3aG`, `fig3a_witness` | `Witnesses.lean` |
| **Figure 4** (`\label{fig:counterexample3}`, `main.tex:596-624`) | `fig4Q`, `fig4_witness` | `Witnesses.lean` |
| Non-degenerate joint-hypothesis witnesses | `fig1Instance`, `headline_nonvacuity_witnesses` | `Witnesses.lean` |

## Module Structure

- `Papers/arxiv_2505_05213.lean`: root re-export module.
- `Papers/arxiv_2505_05213/Defs.lean`: bipartite graphs, bicliques, bicluster graphs, inclusive vertex splitting, BEVS/BEOVS, and CIS quotient graphs.
- `Papers/arxiv_2505_05213/Structural.lean`: Lemma 1 (`lem_noconversion`) and the `BicliqueAssign` cost-tracking machinery.
- `Papers/arxiv_2505_05213/RealizeAssign.lean`: constructive realization of biclique assignments by edit sequences and Lemma 2 (`lem_cis`).
- `Papers/arxiv_2505_05213/Kernel.lean`: Reduction rules 1 and 2 and the `6k` CIS / `6k(k+1)` vertex bounds.
- `Papers/arxiv_2505_05213/FPTCombinatorics.lean`: quotient-graph coloring/guess witness equivalence (`isYesInstance_iff_hasFPTWitness`) and the asymptotic bound `(2k+1)^(6k) · (2k^2+1)^(2k) · (k+1)^3 = O(k^(11k))`.
- `Papers/arxiv_2505_05213/WordRAM/Layout.lean`: CSR graph encoding (`BipartiteInstance`), word-width fits, and memory layout.
- `Papers/arxiv_2505_05213/WordRAM/PartitionRefine{,Steps,Spec}.lean`: linear-time `O(n + m)` partition refinement computing the exact CIS equivalence classes.
- `Papers/arxiv_2505_05213/WordRAM/Reduce{Prog,Spec,Bridge}.lean`: linear-time Word-RAM implementation of Reduction rules 1 and 2 and bridge to `Kernel.lean`.
- `Papers/arxiv_2505_05213/WordRAM/Kernel{Prog,Spec}.lean`: linear-time `O(n + m)` Word-RAM kernelization program and Theorem 1 (`thm_kernel_wordRAM`, `thm_kernel_uniformPolyTime`).
- `Papers/arxiv_2505_05213/WordRAM/FptSearch{Prog,Valid,Eval,Spec}.lean`: nested base-`(2k+1)` / base-`(2sk+1)` odometer search over quotient colorings and split guesses.
- `Papers/arxiv_2505_05213/WordRAM/Fpt{Prog,Stage2Spec,Spec}.lean`: full `O(k^(11k) + n + m)` Word-RAM FPT algorithm and Theorem 2 (`thm_fpt_wordRAM`, `uniformDecidableInTime*`).
- `Papers/arxiv_2505_05213/Witnesses.lean`: compiled witnesses for Formalization Notes 1–2, Figures 1, 3a, and 4, and headline non-vacuity checks.

## Formalization Notes

1. **Boundary case `k = 0` in Theorem 1 (`\label{thm:kernel}`, `main.tex:513-517`, `arXiv:2505.05213`)**:
   Theorem 1 states that BEVS and BEOVS admit a linear-time kernel with at most `6k(k + 1)` vertices
   and at most `6k` CISs. When `k = 0`, `6k(k + 1) = 0`, whereas every bipartite graph on at most `3`
   vertices is already a bicluster graph (hence a yes-instance for every budget), while the 4-vertex
   bipartite path `P₄` (`trivialNoG`) at `k = 0` is a no-instance of both BEVS and BEOVS. Thus no
   equivalent bipartite instance at `k = 0` can have `≤ 6k(k + 1) = 0` vertices; the smallest
   no-instance has `4` vertices (`P₄`, output by `kernelMap` on rejected instances). This boundary
   behavior is witnessed unconditionally by
   `Papers.arxiv_2505_05213.thm_kernel_k_zero_counterexample` (`Witnesses.lean`), and
   `Papers.arxiv_2505_05213.thm_kernel_wordRAM` establishes the sharp bounds:
   - for all `1 ≤ k`: at most `6k` CISs and at most `6k(k + 1)` vertices;
   - for all `k : ℕ`: at most `max (6k) 4` CISs and at most `max (6k(k + 1)) 4` vertices, and on
     every yes-instance at most `6k` CISs and `6k(k + 1)` vertices even at `k = 0`.

2. **Isolated-vertex biclique-decomposition formulation in Lemma 2 (`\label{lem:cis}`, `main.tex:396-401`, `arXiv:2505.05213`)**:
   Lemma 2 states that there exists a solution such that for every CIS `I`, all vertices in `I` are
   either in the same biclique (without being split) or split into the same set of bicliques. When
   "biclique" is interpreted literally as a graph-theoretic connected component of `G_{|σ}` (where
   distinct isolated vertices occupy distinct connected components), this fails for isolated vertices
   even on connected, Rule-1-reduced graphs:
   - at `k = 0` on the edgeless graph `K_{2,0}` (`Papers.arxiv_2505_05213.lem_cis_connectedComponent_counterexample_k0`);
   - at `k = 2` on the connected, Rule-1-reduced 13-vertex bipartite graph `cisIsoCounterG` under
     BEOVS (`Papers.arxiv_2505_05213.lem_cis_connectedComponent_counterexample_beovs`), where
     `inl 0` and `inl 1` form a single CIS yet every valid length-`≤ 2` BEOVS solution isolates both
     vertices into distinct connected components of `G_{|σ}`.

   Under the paper's own convention allowing empty-side bicliques `K_{r,0}` / `K_{0,r}`
   (`main.tex:297-299, 530`), formalized as `BicliqueDecomp`, isolated vertices from the same CIS
   may share a single one-sided biclique `K_{|I|,0}` or `K_{0,|I|}`. With this formulation, Lemma 2
   (`Papers.arxiv_2505_05213.lem_cis`) holds unconditionally for all finite bipartite graphs and
   all `k : ℕ`, and all downstream kernelization and FPT results follow directly.
