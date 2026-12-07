# Repeated Eigenvalues Imply Nodes? A Problem of Planar Differential Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenzi Odani's preprint *"Repeated Eigenvalues Imply Nodes? A Problem of Planar Differential Equations"* (`arXiv:2503.04109v1`).

## Formalization Notes

Source: Kenzi Odani, *"Repeated Eigenvalues Imply Nodes? A Problem of Planar Differential Equations"*, `arXiv:2503.04109v1` (https://arxiv.org/abs/2503.04109).

None.

## Source & Attribution

- **Title**: *Repeated Eigenvalues Imply Nodes? A Problem of Planar Differential Equations*
- **Author(s)**: Kenzi Odani (Department of Mathematics, Aichi University of Education)
- **Copyright**: Copyright © 2025 Kenzi Odani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04109 (`arXiv:2503.04109v1`, `arXiv:2503.04109v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, remarks, examples, and theorems in `arXiv:2503.04109v1` are formalized inside `namespace Papers.arxiv_2503_04109` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

Planar differential equations $\frac{d\mathbf{x}}{dt} = \mathbf{f}(\mathbf{x})$ are modeled on the canonical Euclidean plane `E2 := EuclideanSpace ℝ (Fin 2)` using forward ODE trajectory predicates (`ODE.IsLocalForwardODESol` and `ODE.IsGlobalForwardODESol`), Fréchet derivatives (`fderiv ℝ f`) identified with `2 × 2` real Jacobian matrices via `Matrix.toEuclideanCLM`, and Hölder continuity (`HolderOnWith`).

## Main Results Formalized

| Source item (`arXiv:2503.04109v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1 equilibrium, node, focus, and saddle definitions (`main.tex`, lines 40–56) | `IsEquilibrium`, `IsAttractingEquilibrium`, `IsRepellingEquilibrium`, `IsAngleLiftOn`, `IsAttractingNode`, `IsRepellingNode`, `IsNode`, `IsAttractingFocus`, `IsRepellingFocus`, `IsFocus`, `IsSaddle` | `Definitions.lean` |
| Eigenvalue conditions and $C^{1,\alpha}$ regularity (`main.tex`, lines 205–216, 262–266) | `jacobianMatrix`, `HasEigenvalues`, `HasRealSameSignEigs`, `HasRealOppositeSignEigs`, `HasNonRealNonzeroReEigs`, `IsC1AlphaAt`, `isC1AlphaAt_iff_jacobianMatrix_entries`, `isC1AlphaAt_of_contDiffOn_two` | `Definitions.lean`, `HolderDiagonal.lean` |
| Linear systems including repeated eigenvalues (`main.tex`, lines 219–221) | `linear_repeated_real_attractingNode`, `linear_repeated_real_repellingNode`, `linear_repeated_real_node`, `linear_poincare_criterion` | `DistinctSaddle.lean` |
| **Theorem 1**: Poincaré's criterion for $C^1$ planar systems with distinct eigenvalues $\lambda_1 \neq \lambda_2$ (`main.tex`, lines 229–233, 270–278) | `theorem_1_i`, `theorem_1_ii`, `theorem_1_iii`, `theorem_1` | `DistinctNodeFocus.lean`, `DistinctSaddle.lean` |
| **Example**: $C^1$ logarithmic focus counterexample for repeated eigenvalues $\lambda_1 = \lambda_2 = -1$, $0 \le \varepsilon < 2$ (`main.tex`, lines 238–249, 283–326) | `odaniCounterexampleField`, `odaniCounterexampleField_contDiffOn`, `hasEigenvalues_jacobianMatrix_odaniCounterexampleField`, `isAttractingFocus_odaniCounterexampleField`, `isFocus_odaniCounterexampleField`, `not_isNode_odaniCounterexampleField`, `example_counterexample` | `Counterexample.lean` |
| **Theorem 2**: Poincaré's criterion for $C^{1,\alpha}$ ($\alpha > 0$) planar systems including repeated eigenvalues (`main.tex`, lines 257–260, 328–570) | `isAttractingNode_of_c1Alpha_scalar_neg`, `isAttractingNode_of_c1Alpha_jordan_neg`, `theorem_2_repeated_neg`, `theorem_2_repeated_pos`, `theorem_2_repeated`, `theorem_2_i`, `theorem_2_ii`, `theorem_2_iii`, `theorem_2` | `HolderDiagonal.lean`, `HolderJordan.lean`, `HolderNode.lean` |
| Strictness of $C^2 \subsetneq C^{1,\alpha} \subsetneq C^1$ ($0 < \alpha < 1$) and mutual exclusivity of shapes (`main.tex`, lines 49–55, 265–266) | `not_isC1AlphaAt_odaniCounterexampleField`, `strictC1AlphaJordanField_benchmark`, `not_isFocus_of_isNode`, `not_isSaddle_of_isNode`, `not_isSaddle_of_isFocus`, `nonlinearJordanNodeField_benchmark`, `nonlinear_c1Alpha_benchmarks` | `HolderNode.lean` |

## Module Structure

- `Papers/arxiv_2503_04109/Definitions.lean`: planar carrier `E2`, continuous angle lifts on intervals, ODE angular derivative formula, equilibrium shape predicates, Jacobian eigenvalue predicates, and `IsC1AlphaAt`.
- `Papers/arxiv_2503_04109/NormalForms.lean`: translation and `GL(2, ℝ)` conjugation invariance of trajectories, stability, nodes, foci, saddles, Jacobians, and `IsC1AlphaAt`; real diagonal, rotation-scaling, and Jordan normal forms for `2 × 2` matrices; `O(‖u‖^{1+\alpha})` Taylor remainder estimate under `IsC1AlphaAt`.
- `Papers/arxiv_2503_04109/DistinctNodeFocus.lean`: local `C^1` quadratic Lyapunov attraction infrastructure and proofs of `theorem_1_i` (distinct real same-sign eigenvalues imply a node) and `theorem_1_iii` (complex conjugate eigenvalues with nonzero real part imply a focus).
- `Papers/arxiv_2503_04109/DistinctSaddle.lean`: proof of `theorem_1_ii` (distinct opposite-sign eigenvalues imply a saddle via local stable and unstable invariant graphs), full `theorem_1`, and `linear_poincare_criterion`.
- `Papers/arxiv_2503_04109/Counterexample.lean`: construction and punctured-$C^1$ regularity of `odaniCounterexampleField ε` on `Metric.ball 0 1`, radial sandwich bounds $r_0 e^{-k_1 t} \le r(t) \le r_0 e^{-k_2 t}$, logarithmic divergence $\theta(t) \to +\infty$, and proof of `example_counterexample`.
- `Papers/arxiv_2503_04109/HolderDiagonal.lean`: coordinate-entry characterization `isC1AlphaAt_iff_jacobianMatrix_entries`, inclusion `isC1AlphaAt_of_contDiffOn_two`, and Case 1 (`J = \lambda I`, $\lambda < 0$) of the repeated-eigenvalue `C^{1,\alpha}` node proof via integrable angular-velocity decay.
- `Papers/arxiv_2503_04109/HolderJordan.lean`: Case 2 (non-diagonalizable Jordan block) of the repeated-eigenvalue `C^{1,\alpha}` node proof via barrier persistence for $h(t) = |\lambda|\cos^2\theta(t) - b e^{-\mu t}$ and monotone boundedness of $\theta(t)$ away from $(n + \tfrac{1}{2})\pi$.
- `Papers/arxiv_2503_04109/HolderNode.lean`: synthesis of `theorem_2`, proof that `odaniCounterexampleField ε` is not `C^{1,\alpha}` at `0` for any $\alpha > 0$, mutual exclusivity of `IsNode`, `IsFocus`, and `IsSaddle`, and concrete nonlinear smooth and `C^{1,\alpha} \setminus C^2` benchmarks.
