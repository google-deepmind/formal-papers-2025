# Density of Traceable Graphs (`arXiv:2506.22269v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Density of Traceable Graphs* (`arXiv:2506.22269v1`), by Michal Dvořák, Dušan Knop, Michal Opler, Jan Pokorný, Ondřej Suchý, and Krisztina Szilágyi, compiled against `main.tex` (LIPIcs v1 preprint).

## Source & Attribution

- **Title**: *Density of Traceable Graphs*
- **Author(s)**: Michal Dvořák, Dušan Knop, Michal Opler, Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi
- **Copyright**: Copyright © 2025 Michal Dvořák, Dušan Knop, Michal Opler, Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi (`\Copyright{Dvořák et al.}`)
- **Source**: https://arxiv.org/abs/2506.22269 (`arXiv:2506.22269v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms or conjecture assumptions, and zero unproved hypotheses.

- **Covered source scope**: Every compiled definition, lemma, theorem, corollary, remark, and proof argument in `main.tex` (`arXiv:2506.22269v1`, Sections 2 and 3, L212–540, numbered Theorem 1–Theorem 19 under LIPIcs shared `[theorem]` numbering), including the logarithmic remark (`main.tex:509`).
- **Explicit domain guards**: Totalized real/natural operations are explicitly guarded to match their intended mathematical domains (`2 ≤ Fintype.card V` in Theorems 5, 7, and 13 so `1 ≤ mim(G)` and `2 ≤ n`; `2 ≤ d` / `2 ≤ G.modularWidth` or `max G.modularWidth 2` in Theorem 11 since cographs satisfy `mw(G) = 0`; `1 ≤ d` in Theorem 14; `1 ≤ n₀` in Lemma 15).

## Formalization Notes

1. **Omitted traceability hypothesis in `cor:lower_bound_dtcog` (`main.tex:525-531`, Corollary 18, `arXiv:2506.22269v1`)**:
   - The literal statement in `main.tex:525-528` asks for a graph on $n \ge 4 \cdot \max\{\operatorname{dist}_{\Pi}(G), 1\}$ vertices (where $\Pi$ is the class of cographs) without assuming $G$ is traceable, although the proof at `main.tex:530` invokes Theorem 9 (`thm:lower_bound_cograph`) and Lemma 15 (`lem:transforming_to_distance_to_pi`), both of which require traceability. Without traceability, the inequality fails on edgeless cographs: for `(⊥ : SimpleGraph (Fin 8))`, `distanceToClass IsCograph = 0`, `8 ≥ 4 * max 0 1`, and `edgeFinset.card = 0`, while `(1 / 8) * 8 * Real.logb 2 (8 / 2) = 2 > 0`.
   - Formalized under standard Lean axioms in `Papers/arxiv_2506_22269/DistanceToClass.lean`: counterexample `Papers.arxiv_2506_22269.not_lower_bound_dtcog_without_traceable` and sharp repair `Papers.arxiv_2506_22269.lower_bound_dtcog` restoring `(hham : G.HasHamiltonianPath)`, matching `Papers.arxiv_2506_22269.upper_bound_dtcog`.
2. **Intermediate proof inequality in `thm:lower_bound_maximum_induced_matching` (`main.tex:273-279`, Theorem 5, `arXiv:2506.22269v1`)**:
   - The statement of Theorem 5 (`main.tex:264-266`) holds and is formalized in full as `Papers.arxiv_2506_22269.lower_bound_maximum_induced_matching`. In the proof text (`main.tex:273-279`), however, $|E(\overline{H})| - (n - 2) \le 4(|E(G)| - (n - 1))$ subtracts only the $n - 2$ consecutive pairs along the Hamiltonian path $P$, overlooking pairs of path edges separated by one intervening edge (at path-edge distance $2$), which also lie in $E(\overline{H})$ without witnessing an edge of $E(G) \setminus E(P)$. On `pathGraph 5`, `H` has only one edge (`{{0, 1}, {3, 4}}`), so `|E(Hᶜ)| = 5`, `n - 2 = 3`, and `4(|E(P₅)| - 4) = 0`, giving `5 - 3 = 2 > 0`.
   - Formalized in `Papers/arxiv_2506_22269/InducedMatching.lean`: `Papers.arxiv_2506_22269.not_compl_edge_gap_bound_pathGraph_five` witnesses the intermediate inequality failure on `pathGraph 5`, while `Papers.arxiv_2506_22269.lower_bound_maximum_induced_matching` subtracts both consecutive (`n - 2`) and gap-1 (`n - 3`) pairs along `P` to obtain `|E(Hᶜ)| - (n - 2) - (n - 3) ≤ 4(|E(G)| - (n - 1))` and deduce the exact `n^2 / (8 * p)` bound.
3. **Intermediate edge bound in the proof of `thm:upper_bound_cograph` (`main.tex:341`, Theorem 10, `arXiv:2506.22269v1`)**:
   - The theorem statement (`main.tex:337-339`) holds cleanly. The proof text at `main.tex:341` writes $2^k k \le n \log_2(n)$ for $n = 2^k - 1$, which fails for every $k \ge 1$ (`Papers.arxiv_2506_22269.not_cograph_pow_two_sub_one_proof_bound`), whereas the recursive join construction yields $(2^k - 1)(k - 1) \le n \log_2 n$ edges (`exists_traceable_cograph_pow_two_sub_one`, `upper_bound_cograph` in `Papers/arxiv_2506_22269/Cographs.lean`).
4. **Cograph base `mw(G) = 0` guard in `thm:lower_bound_modular_width` (`main.tex:238-241, 349-376`, Theorem 11, `arXiv:2506.22269v1`)**:
   - By the modular-width definition in `main.tex:238-241`, a graph is a cograph if and only if $\operatorname{mw}(G) = 0$. Theorem 11 (`main.tex:349-351`) states the lower bound $\frac{1}{4} n \log_d(n)$ with $d = \operatorname{mw}(G)$ without excluding $d = 0$, even though $\log_0(n)$ is mathematically undefined (totalized to $0$ in Lean) and the proof at `main.tex:354` requires a modular partition of size $p \le d$.
   - Formalized in `Papers/arxiv_2506_22269/ModularWidth.lean`: `Papers.arxiv_2506_22269.lower_bound_modular_width` explicitly guards `2 ≤ G.modularWidth` (covering all non-cographs, which satisfy `4 ≤ G.modularWidth`, as recorded in `lower_bound_modular_width_of_not_isCograph`), while `lower_bound_hasModularWidth` (`2 ≤ d`, `G.HasModularWidth d`) and `lower_bound_modular_width_max` (base `max G.modularWidth 2`, matching Theorem 9 on cographs) cover cographs and all traceable graphs uniformly.

## Module Map

- **Modules directory**: [Papers/arxiv_2506_22269/](Papers/arxiv_2506_22269/)
- **Paper modules** (`namespace Papers.arxiv_2506_22269`):
  - [Preliminaries.lean](Papers/arxiv_2506_22269/Preliminaries.lean) — Turán's theorem, finite Jensen inequalities, traceable edge bound, and Hamiltonian-path contiguous run splitting (`contiguousRuns`)
  - [InducedMatching.lean](Papers/arxiv_2506_22269/InducedMatching.lean) — bounded maximum induced matching (`thm:lower_bound_maximum_induced_matching`, `thm:upper_bound_maximum_induced_matching`)
  - [NeighborhoodDiversity.lean](Papers/arxiv_2506_22269/NeighborhoodDiversity.lean) — bounded neighborhood diversity (`thm:lower_bound_nd`, `thm:upper_bound_nd`)
  - [Cographs.lean](Papers/arxiv_2506_22269/Cographs.lean) — traceable cographs (`thm:lower_bound_cograph`, `thm:upper_bound_cograph`)
  - [ModularWidth.lean](Papers/arxiv_2506_22269/ModularWidth.lean) — bounded modular-width (`thm:lower_bound_modular_width`, `thm:upper_bound_modular_width`)
  - [ShrubDepth.lean](Papers/arxiv_2506_22269/ShrubDepth.lean) — bounded shrub-depth (`thm:lower_bound_sd`, `thm:upper_bound_sd`)
  - [DistanceToClass.lean](Papers/arxiv_2506_22269/DistanceToClass.lean) — vertex deletion distance reductions (`lem:transforming_to_distance_to_pi`, L509 remark), cluster vertex deletion number (`cor:lower_bound_cvdn`, `thm:upper_bound_cvdn`), and distance to cograph (`cor:lower_bound_dtcog`, `thm:upper_bound_dtcog`)
- **Reusable graph-decomposition library leaves (`PaperLib`)**:
  - [NeighborhoodDiversity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/StructuralDecomposition/NeighborhoodDiversity.lean) — `SimpleGraph.IsTwinClass`, `SimpleGraph.IsTwinPartition`, `SimpleGraph.HasNeighborhoodDiversity`, `SimpleGraph.neighborhoodDiversity`
  - [ModularWidth.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/StructuralDecomposition/ModularWidth.lean) — `SimpleGraph.ModularExpr`, `SimpleGraph.HasModularWidth`, `SimpleGraph.modularWidth`, and prime/cograph/partition characterizations
  - [ShrubDepth.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/StructuralDecomposition/ShrubDepth.lean) — `SimpleGraph.ShrubTree`, `SimpleGraph.HasTreeModel`, `SimpleGraph.HasShrubDepth`, depth-1 twin characterization, root-child sector decomposition, and root-fan constructor
  - [DistanceToClass.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/StructuralDecomposition/DistanceToClass.lean) — `SimpleGraph.IsModulator`, `SimpleGraph.distanceToClass`, `SimpleGraph.clusterVertexDeletionNumber`, and traceable cluster graph rigidity

## Formalized Results (`main.tex`)

| Source item & label (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Theorem 1 (Turán, L217–219) | `Papers.arxiv_2506_22269.turan_edge_bound` | `Preliminaries.lean` |
| Lemma 2 (Jensen, L221–224) | `Papers.arxiv_2506_22269.jensen_sum`, `jensen_half_mul_pred`, `jensen_sq`, `jensen_mul_logb`, `jensen_rpow` | `Preliminaries.lean` |
| Neighborhood diversity (L226) | `SimpleGraph.HasNeighborhoodDiversity`, `SimpleGraph.neighborhoodDiversity` | `PaperLib` |
| Modular-width (L228–241) | `SimpleGraph.ModularExpr`, `SimpleGraph.HasModularWidth`, `SimpleGraph.modularWidth` | `PaperLib` |
| Definitions 3–4 (Tree-model & Shrub-depth, L244–256) | `SimpleGraph.ShrubTree`, `SimpleGraph.HasTreeModel`, `SimpleGraph.HasShrubDepth` | `PaperLib` |
| Distance to `Π` & `cvdn` (L259) | `SimpleGraph.IsModulator`, `SimpleGraph.distanceToClass`, `SimpleGraph.clusterVertexDeletionNumber` | `PaperLib` |
| Theorem 5 (`thm:lower_bound_maximum_induced_matching`, L264–280) | `Papers.arxiv_2506_22269.lower_bound_maximum_induced_matching`, `not_compl_edge_gap_bound_pathGraph_five` | `InducedMatching.lean` |
| Theorem 6 (`thm:upper_bound_maximum_induced_matching`, L282–287) | `Papers.arxiv_2506_22269.upper_bound_maximum_induced_matching` | `InducedMatching.lean` |
| Theorem 7 (`thm:lower_bound_nd`, L290–312) | `Papers.arxiv_2506_22269.lower_bound_nd` | `NeighborhoodDiversity.lean` |
| Theorem 8 (`thm:upper_bound_nd`, L314–319) | `Papers.arxiv_2506_22269.upper_bound_nd` | `NeighborhoodDiversity.lean` |
| Theorem 9 (`thm:lower_bound_cograph`, L323–335) | `Papers.arxiv_2506_22269.lower_bound_cograph` | `Cographs.lean` |
| Theorem 10 (`thm:upper_bound_cograph`, L337–346) | `Papers.arxiv_2506_22269.exists_traceable_cograph_pow_two_sub_one`, `upper_bound_cograph`, `not_cograph_pow_two_sub_one_proof_bound` | `Cographs.lean` |
| Theorem 11 (`thm:lower_bound_modular_width`, L349–376) | `Papers.arxiv_2506_22269.lower_bound_hasModularWidth`, `lower_bound_modular_width`, `lower_bound_modular_width_of_not_isCograph`, `lower_bound_modular_width_max` | `ModularWidth.lean` |
| Theorem 12 (`thm:upper_bound_modular_width`, L378–391) | `Papers.arxiv_2506_22269.upper_bound_modular_width` | `ModularWidth.lean` |
| Theorem 13 (`thm:lower_bound_sd`, L396–428) | `Papers.arxiv_2506_22269.lower_bound_sd` | `ShrubDepth.lean` |
| Theorem 14 (`thm:upper_bound_sd`, L430–492) | `Papers.arxiv_2506_22269.upper_bound_sd` | `ShrubDepth.lean` |
| Lemma 15 (`lem:transforming_to_distance_to_pi`, L495–507) | `Papers.arxiv_2506_22269.transforming_to_distance_to_pi` | `DistanceToClass.lean` |
| Logarithmic remark (L509) | `Papers.arxiv_2506_22269.transforming_to_distance_to_pi_log` | `DistanceToClass.lean` |
| Corollary 16 (`cor:lower_bound_cvdn`, L511–516) | `Papers.arxiv_2506_22269.lower_bound_cvdn` | `DistanceToClass.lean` |
| Theorem 17 (`thm:upper_bound_cvdn`, L518–523) | `Papers.arxiv_2506_22269.upper_bound_cvdn` | `DistanceToClass.lean` |
| Corollary 18 (`cor:lower_bound_dtcog`, L525–531) | `Papers.arxiv_2506_22269.lower_bound_dtcog` (repaired), `not_lower_bound_dtcog_without_traceable` (`Fin 8` counterexample) | `DistanceToClass.lean` |
| Theorem 19 (`thm:upper_bound_dtcog`, L533–539) | `Papers.arxiv_2506_22269.upper_bound_dtcog` | `DistanceToClass.lean` |
