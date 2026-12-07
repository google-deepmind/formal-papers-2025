# Multiobjective Programming and Weighting Scalar Problem (`arXiv:2509.01108v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of **Vsevolod I. Ivanov**, *"Multiobjective Programming and Weighting Scalar Problem"*, `arXiv:2509.01108v1` (2025), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorem or open-conjecture assumptions.

## Formalization Notes

**Paper**: *Multiobjective Programming and Weighting Scalar Problem* by Vsevolod I. Ivanov (`arXiv:2509.01108v1`).

- **Minor wording note in the proof of Theorem 3 (`ScalarizationMultiobjective.tex`, line 530)**: The concluding sentence of the proof of Theorem 3 writes "which implies that $f$ is strictly invex" where "(P) is strictly KT-invex" is intended; the displayed inequalities immediately preceding it establish both the strict invexity inequality on $f$ and the active-constraint inequality on $g$, so the formalized statement (`forall_isKTStationaryPoint_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex`) matches the intended theorem directly.

## Source & Attribution

- **Title**: Multiobjective Programming and Weighting Scalar Problem
- **Author**: Vsevolod I. Ivanov (Department of Mathematics, Technical University of Varna, Bulgaria)
- **Copyright**: Copyright © 2025 Vsevolod I. Ivanov, retained under the license below.
- **Source**: https://arxiv.org/abs/2509.01108 (`arXiv:2509.01108v1`, submitted 2025-09-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available" basis without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2509.01108.lean` and `Papers/arxiv-2509.01108/*.lean`) and companion markdown files (`README.md`) are an AI-generated formalization adapted from `arXiv:2509.01108v1`, translating the mathematical definitions, propositions, examples, and theorems into machine-checked Lean 4 code. No endorsement by or affiliation with Vsevolod I. Ivanov is implied.

## Mathematical Scope

All compiled definitions, theorems of the alternative, propositions, examples, and characterizations in Sections 2–4 of `arXiv:2509.01108v1` are formalized over the Euclidean decision space `EuclideanSpace ℝ (Fin s)`, objective space `Fin n → ℝ`, and inequality constraint space `Fin m → ℝ`:

1. **Preliminaries (`Preliminaries.lean`, Section 2)**:
   - Jacobian matrix `Papers.arxiv_2509_01108.jacobianMatrix` and directional derivative / Euclidean gradient bridges.
   - Gordan's Theorem of the Alternative (`Papers.arxiv_2509_01108.gordan_alternative`) and Motzkin's Theorem of the Alternative (`Papers.arxiv_2509_01108.motzkin_alternative`), proved algebraically via `PaperLib.Optimization.IntegerProgramming.Motzkin`.
   - Weakly efficient solutions (`Multiobjective.IsWeaklyEfficient`), vector critical points (`Papers.arxiv_2509_01108.IsVectorCriticalPoint`), and global / unique global solutions of the weighting scalar problem `(P_λ)` (`Papers.arxiv_2509_01108.IsWeightingGlobalSol`, `Papers.arxiv_2509_01108.IsUniqueWeightingGlobalSol`) over `Multiobjective.stdSimplexSet n`.
   - **Proposition 1** (`Papers.arxiv_2509_01108.exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isWeaklyEfficient`) and **Proposition 2** (`Papers.arxiv_2509_01108.isWeaklyEfficient_of_isWeightingGlobalSol`).

2. **Unconstrained Multiobjective Programming (`UnconstrainedInvex.lean`, Proposition 3 & Section 3)**:
   - **Definition 3** (vector invexity, `Papers.arxiv_2509_01108.IsInvexOn`) and **Proposition 3** (`Papers.arxiv_2509_01108.IsInvexOn.isWeightingGlobalSol_of_isVectorCriticalPoint`).
   - **Example 1** (`Papers.arxiv_2509_01108.ivanovExampleObj`): piecewise quadratic/quartic convex differentiable objective map $f : \mathbb{R} \to \mathbb{R}^2$ whose weakly efficient set, vector critical set, and positive-weight global solution set of `(P_λ)` all equal $[-1, 1]$, while Gordan's strict primal system (2) at $\bar x = 0$ is unsolvable (`Papers.arxiv_2509_01108.not_exists_gordan_system_ivanovExampleObj`).
   - **Definition 4** (strict vector invexity, `Papers.arxiv_2509_01108.IsStrictlyInvexOn`), **Theorem 1** (`Papers.arxiv_2509_01108.forall_isVectorCriticalPoint_isUniqueWeightingGlobalSol_iff_isStrictlyInvexOn`), **Theorem 2** (`Papers.arxiv_2509_01108.forall_isVectorCriticalPoint_isWeightingGlobalSol_iff_isInvexOn`), and clarified Theorem 2.4 in Ref. [osu99], together with a non-convex two-variable strictly invex benchmark witness (`Papers.arxiv_2509_01108.exists_nonconvex_isStrictlyInvexOn_witness_fin_two`).

3. **Weighting Scalar Problem and Kuhn–Tucker Stationary Points (`ConstrainedKTInvex.lean`, Section 4)**:
   - Inequality-constrained feasible set `Multiobjective.ineqFeasibleSet`, active constraint set `Multiobjective.activeIneqSet`, Kuhn–Tucker constraint qualification `Multiobjective.HasKuhnTuckerCQ` (with affine and $C^2$ strict-active-descent criteria in `PaperLib.Optimization.Multiobjective.KuhnTucker`), the **Kuhn–Tucker Theorem** (`Papers.arxiv_2509_01108.kuhn_tucker_theorem`), and **Definition 5** (Kuhn–Tucker stationary points, `Papers.arxiv_2509_01108.IsKTStationaryPoint`).
   - **Definition 6** (KT-invexity, `Papers.arxiv_2509_01108.IsKTInvex`) and **Definition 7** (strict KT-invexity, `Papers.arxiv_2509_01108.IsStrictlyKTInvex`).
   - **Theorem 3** (`Papers.arxiv_2509_01108.forall_isKTStationaryPoint_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex`), **Proposition 4** (`Papers.arxiv_2509_01108.IsKTInvex.isWeightingGlobalSol_of_isKuhnTuckerTriple`), **Theorem 4** (`Papers.arxiv_2509_01108.forall_isKTStationaryPoint_isWeightingGlobalSol_iff_isKTInvex`), clarified Theorem 3.6 in Ref. [osu99], and a non-convex multi-dimensional (`s = 2, n = 2, m = 2`) nonlinear constrained witness (`Papers.arxiv_2509_01108.exists_nonconvex_strictlyKTInvex_constrained_witness_fin2`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, Defs. 1–2, Props. 1–2) | `Papers/arxiv-2509.01108/Preliminaries.lean` | `gordan_alternative`, `motzkin_alternative`, `IsVectorCriticalPoint`, `IsWeightingGlobalSol`, `IsUniqueWeightingGlobalSol`, `exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isWeaklyEfficient`, `isWeaklyEfficient_of_isWeightingGlobalSol` |
| Section 2 (Prop. 3) & Section 3 (Defs. 3–4, Ex. 1, Thms. 1–2) | `Papers/arxiv-2509.01108/UnconstrainedInvex.lean` | `IsInvexOn`, `IsStrictlyInvexOn`, `IsInvexOn.isWeightingGlobalSol_of_isVectorCriticalPoint`, `ivanovExampleObj`, `not_exists_gordan_system_ivanovExampleObj`, `forall_isVectorCriticalPoint_isUniqueWeightingGlobalSol_iff_isStrictlyInvexOn`, `forall_isVectorCriticalPoint_isWeightingGlobalSol_iff_isInvexOn` |
| Section 4 (KT Theorem, Defs. 5–7, Prop. 4, Thms. 3–4) | `Papers/arxiv-2509.01108/ConstrainedKTInvex.lean` | `kuhn_tucker_theorem`, `IsKTStationaryPoint`, `IsKTInvex`, `IsStrictlyKTInvex`, `forall_isKTStationaryPoint_isUniqueWeightingGlobalSol_iff_isStrictlyKTInvex`, `IsKTInvex.isWeightingGlobalSol_of_isKuhnTuckerTriple`, `forall_isKTStationaryPoint_isWeightingGlobalSol_iff_isKTInvex` |
| Paper Umbrella | `Papers/arxiv-2509.01108.lean` | Public re-export of all three modules |
