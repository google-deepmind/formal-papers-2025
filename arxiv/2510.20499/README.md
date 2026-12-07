# GPU-Accelerated Primal Heuristics for Mixed Integer Programming (`arXiv:2510.20499v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, domain-propagation and primal-heuristic
operators, and structural soundness and invariance properties in `arXiv:2510.20499v2`.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *GPU-Accelerated Primal Heuristics for Mixed Integer Programming*
- **Author(s)**: Akif Çördük, Piotr Sielski, Alice Boucher, and Kumar Aatish
- **Copyright**: Copyright © 2025 Akif Çördük, Piotr Sielski, Alice Boucher, and Kumar Aatish,
  retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2510.20499 (formalized version: `arXiv:2510.20499v2`, submitted
  2025-10-30; 39th Conference on Neural Information Processing Systems (NeurIPS 2025) Workshop:
  *ScaleOPT: GPU-Accelerated and Scalable Optimization*main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2510_20499/`,
  `Papers/arxiv_2510_20499.lean`, and `README.md` constitute an AI-generated Lean 4
  formalization adapted from the source preprint by translating and formalizing its mathematical
  definitions, algorithmic operators, and structural properties. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. Empirical Scope**: `main.tex` (`arXiv:2510.20499v2`)
  is an algorithmic and computational optimization paper without numbered `theorem` or `lemma`
  environments. All mathematical problem formulations, bound-propagation and primal-heuristic
  operators, and mathematical soundness, monotonicity, duality, and sparsity-invariance properties
  from Sections 1–3 and Appendix A (Algorithms 1–2) are formalized and proved across five modules
  and jointly instantiated on a concrete non-degenerate mixed-integer linear program
  (`Optimization.benchmarkMILP`). Hardware-level CUDA execution details (warp/stream scheduling,
  CUDA Graphs, cooperative groups, and floating-point Kahan summation registers) and the empirical
  10-minute H100 GPU vs. EPYC CPU benchmark runs over the 240 external MIPLIB2017 instances
  reported in Section 3 (Table 1) are outside mathematical
  formalization scope.

## Section-to-Module Mapping

| Source Section (`main.tex`, `arXiv:2510.20499v2`) | Module | Formalized Content |
|:--- |:--- |:--- |
| Sec. 1 (lines 107–126) & Sec. 3 (lines 232–241) | [`Defs.lean`](Papers/arxiv_2510_20499/Defs.lean) | Canonical `MixedIntegerLinearProgram` formulation, LP relaxation and $\varepsilon$-tolerance feasibility, `Matrix.halfspacePolyhedron` and `mixedIntPoints` bridges, branch-and-cut dual-bound fathoming, LP polishing, `minActivity` / `maxActivity` box bounds and exact attainment, MIPLIB2017 `primalGap` metric (`[0, 1]` bounds, opposite-sign sharpness, scale invariance), and `benchmarkMILP` (exact MILP optimum `-9` vs. LP relaxation optimum `-19/2`). |
| Sec. 2.1 (lines 130–160) & Sec. 2.2 (`\label{probecache}`, lines 165–172) | [`BoundPropagation.lean`](Papers/arxiv_2510_20499/BoundPropagation.lean) | Savelsbergh `impliedLowerCand` / `impliedUpperCand`, guarded `EReal` and `tightenLower` / `tightenUpper` / `tightenIntLower` / `tightenIntUpper` operators, `t`-step and threshold-terminated feasible-set invariance, sub-box lattice monotonicity, multi-block two-pass reduction equivalence, `logRadixBin` factor-of-2 bounds, `interleavedBufferEquiv` (`2i` / `2i + 1`), exhaustive binary/boxed-midpoint/one-sided probing splits, probing-cache warm-start dominance and conflict soundness, and `HasNegatedSigns` / `flippedMinActivity` violation metrics. |
| Sec. 2.2 (line 170), Sec. 2.3 (`\label{rounding}`, lines 173–184) & App. A Alg. 1 (`\label{alg:rounding}`, lines 274–324) | [`PropagationRounding.lean`](Papers/arxiv_2510_20499/PropagationRounding.lean) | Binary/ternary/general `varIntervalClass` and `intFractDist` initial sort, `upperActivitySlack` / `lowerActivitySlack`, `unitSlackConsumption` and `impliedSlackScore` ($S_i = \sum_{c \in C} s_{ic}^2$) with lower-to-upper constraint duality, positive row-scaling invariance, and stable `List.mergeSort` tie-breaking, 3-criteria lexicographic probing priority, `repairBoundShift` / `applyRepairShift` single-constraint repair, post-repair propagation infeasibility and ground-truth fixed-variable propagation separation witnesses, `roundingBulkSize` ($\propto \sqrt{\text{remaining}}$, last 36 single-variable threshold), and two-probe + LP-polish MILP soundness. |
| Sec. 2.4 (lines 185–213) | [`LocalSearch.lean`](Papers/arxiv_2510_20499/LocalSearch.lean) | Single-variable LHS deltas and binary flip updates, `constraintViolation` and Lagrangian `weightedViolation`, Mixed Tight Moves (`mtmTarget`, `intMtmTarget`), feasibility-preserving Lift Moves (`liftMoveValue`, `intLiftMoveValue`), `IsBreakthroughMove`, 2-level lexicographic move scoring, `SharesConstraint` and `distTwoGraph` with sparse SpMM / `Matrix.normalMatrix` characterization, quadratic $O(N^2)$ edge bound and single-dense-row tightness, exact LHS / MTM / violation-delta invariance outside the distance-2 neighborhood, and 32-nonzero prefix-sum warp chunking. |
| Sec. 1 (line 124), Sec. 2.5 (lines 214–226) & App. A Alg. 2 (`\label{alg:fused_heuristic}`, lines 326–378) | [`FeasibilityPump.lean`](Papers/arxiv_2510_20499/FeasibilityPump.lean) | `fpL1Dist` metric and zero-distance MILP feasibility, epigraph LP linearization and `fpWarmStartSlack` PDLP primal warm-start equivalence, Objective FP and Two-Stage FP distances, `roundNearestVec` optimality, Fischetti–Glover–Lodi monotonicity and trajectory convergence, concrete witness of propagated rounding strictly increasing `fpL1Dist` while escaping a nearest-rounding cycle, $10\%$ `IsFPCycleDetected` rule, `addObjectiveCut` anytime breakthrough improvement and `primalGap` decrease, and end-to-end fused trajectory verification on `benchmarkMILP`. |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2510_20499'
```
