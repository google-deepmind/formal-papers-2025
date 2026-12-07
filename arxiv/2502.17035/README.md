# Formalization of *Revisited Convergence of Dolev et al.'s BFS Spanning Tree Algorithm*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Karine Altisen and Marius Bozga, *Revisited Convergence of
Dolev et al.'s BFS Spanning Tree Algorithm* (`arXiv:2502.17035v1`), proving unconditional
convergence (well-foundedness / termination) and silent self-stabilization of Dolev et al.'s
BFS spanning tree algorithm under an unfair daemon with unbounded distance variables, under
standard Lean axioms.

## Source & Attribution

- **Title**: *Revisited Convergence of Dolev et al BFS Spanning Tree Algorithm*
- **Author(s)**: Karine Altisen, Marius Bozga
- **Copyright**: Copyright © 2025 Karine Altisen, Marius Bozga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17035 (`arXiv:2502.17035v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Module Overview

All definitions, lemmas, propositions, and theorems live inside `namespace Papers.arxiv_2502_17035`
and build directly on `Mathlib.Combinatorics.SimpleGraph`, `Mathlib.Order.PiLex`, and
`Cslib.Foundations.Relation` (`Relation.SN`, `Relation.Terminating`, `Relation.Normal`,
`Relation.Normalizing`, `Relation.Preserves`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_17035/Defs.lean` | Abstract union-termination criterion (Proposition 1 and corollary), `Config`, `minNeighborDist`, Algorithm 1 action guards, `Step`, step partition `RStep`/`DStep`/`PStep`, and deterministic list-based `parDist`/`DetStep`. |
| `Papers/arxiv_2502_17035/Bounds.lean` | Distance aggregates (`maxD`, `minD`, `sumD`), preorder `dLe`, bottom/top configurations (`dbot`, `dtop`), Lemmas 3 and 4, and invariant bounding set `boundSet` (Proposition 2(a)). |
| `Papers/arxiv_2502_17035/SmoothSteps.lean` | Edge smoothness (`edgeSmooth`), edge rank (`edgeRank`), smooth/non-smooth steps (`IsSmoothStep`), minimal active non-smooth rank `k*` (`minActiveNonSmoothRank`), edge sets `E_{γ, k}` (`nonSmoothEdges`), and Lemmas 5, 6, and 7. |
| `Papers/arxiv_2502_17035/Convergence.lean` | Finite potential domain `PotentialDomain`, `par`-independent potential `potential`, well-founded orders `setLex` and `potentialRel`, Proposition 2, Lemmas 1 and 2, Theorem 1, Equation (1) (`terminating_step`), terminal BFS spanning tree specification, and diamond-graph witness. |
| `Papers/arxiv_2502_17035.lean` | Public umbrella exporting all four modules. |

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2502_17035.*`) |
| :--- | :--- |
| Algorithm 1 (`alg`, L309–357) | `Config`, `minNeighborDist`, `rootEnabled`, `cdEnabled`, `cpEnabled`, `Step`, `parDist`, `DetStep` |
| Equation (1) (`ass:well-founded:step`, L532–534) | `terminating_step`, `terminating_detStep`, `isEmpty_infinite_execution`, `normalizing_step` |
| Step partition (L545–562) | `RStep`, `DStep`, `PStep`, `step_iff_partition` |
| Proposition 1 (`prop:well-founded`, L568–583) | `sn_sup_of_abstraction` |
| Corollary of Proposition 1 (L607–612) | `terminating_sup_of_abstraction` |
| Lemma 1 (`lemma:p-steps:wf`, L618–620) | `terminating_pStep` |
| Proposition 2 (`prop:dstep-potential`, L643–657) | `boundSet`, `PotentialDomain`, `potential`, `potentialRel`, `dstep_potential_properties` |
| Lemma 2 (`lemma:dp-steps:wf`, L663–665) | `terminating_dStep_sup_pStep` |
| Theorem 1 (L712–714) | `terminating_partition` |
| Lemma 3 (`lemma:bounds:basic`, L801–814) | `dbot_dLe`, `dLe_dtop`, `dbot_idem`, `dtop_idem`, `dbot_mono`, `dtop_mono` |
| Lemma 4 (`lemma:bounds:dstep`, L822–834) | `dbot_dLe_of_dStep`, `dtop_dLe_of_dStep`, `bounds_of_dStep_reflTransGen` |
| Lemma 5 (`lemma:dsteps:smooth`, L890–899) | `smoothStep_not_edgeSmooth_iff`, `smoothStep_edgeRank_eq`, `smoothStep_sumD_lt` |
| Lemma 6 (`lemma:dsteps:nonsmooth`, L936–950) | `nonSmoothStep_le_rank`, `nonSmoothStep_lt_rank`, `nonSmoothStep_exists_rank_eq` |
| Lemma 7 (`lemma:dsteps`, L1009–1019) | `nonSmoothEdges_eq_of_smoothStep`, `nonSmoothEdges_eq_of_nonSmoothStep_lt`, `nonSmoothEdges_ssubset_of_nonSmoothStep` |
| Terminal BFS tree specification (L402–405, L512–518) | `normal_step_d_eq_dist`, `normal_step_par_dist`, `converges_to_bfs_spanning_tree` |

## Formalization Notes

- **Orientation of well-foundedness**: The source paper writes `WellFounded Step` and `Acc Step γ`
  to express that every forward execution `γ₀ → γ₁ → γ₂ → ...` is finite (`main.tex:536-542`). In
  Lean 4 and `Cslib.Foundations.Relation`, this corresponds directly to `Relation.Terminating R`
  (`WellFounded (fun a b ↦ R b a)`) and `Relation.SN R x` (`Acc (fun a b ↦ R b a) x`).
- **Generalization of Proposition 1**: The direct accessibility proof of `sn_sup_of_abstraction`
  does not require transitivity of `E₁` (listed in `prop:well-founded`, `main.tex:571`), strictly
  generalizing Proposition 1 while remaining directly applicable to Lemma 2 and Theorem 1.
- **Total potential domain**: In Proposition 2(b) (`main.tex:649-650`, `main.tex:1064-1073`), the
  codomain `D(γ₀)` bounds the sum component to `[sum_d (γ₀^⊥), sum_d (γ₀^⊤)]` while declaring
  `π_{γ₀} : Γ → D(γ₀)` on all configurations. In `potential`, the sum component is clamped to
  `[sumD (dbot γ₀), sumD (dtop γ₀)]`, which agrees identically with `sumD γ` for every
  `γ ∈ boundSet γ₀` (`potential_sumVal_of_mem_boundSet`) and remains independent of `par`-variables.
- **Channel and edge modeling**: Network topologies are modeled using Mathlib's `SimpleGraph V`
  with `[Finite V]` and `G.Connected`. Non-root parent pointers are typed as incident neighbors
  `{ q : V // G.Adj p q }` (matching the atomic-state channel model in `main.tex:362-369`), and
  undirected edges are modeled canonically via `Sym2 V` (`G.edgeSet` / `G.edgeFinset`). Both the
  general relational `CP` step (`Step`) and the literal first-in-list `Par_dist` step (`DetStep`)
  are formalized and proved terminating.
